import ACS4.P2Defs

/-!
# Euler homothetic reference for universal `P₂` (words `ii`)

Real collinear central configurations in relative coordinates `(u, v) = (q 0 - q 1, q 2 - q 1)`,
their transverse (imaginary) linearization with eigenvalue `-κ`, `κ > λ`, the homothetic
collapse–ejection reference and the transverse variation solving the linearized field.
-/

noncomputable section

open Filter Topology Set

namespace ACS4

/-! ### Real kernels and accelerations at real collinear states -/

/-- Real kernel `x / |x|^3`. -/
def kr (x : ℝ) : ℝ := (|x| ^ 3)⁻¹ * x

theorem kern_ofReal (x : ℝ) : kern (x : ℂ) = ((kr x : ℝ) : ℂ) := by
  simp [kern, kr, Complex.real_smul]

theorem kr_neg (x : ℝ) : kr (-x) = -kr x := by
  simp [kr]

theorem kr_of_pos {x : ℝ} (hx : 0 < x) : kr x = 1 / x ^ 2 := by
  unfold kr
  rw [abs_of_pos hx]
  field_simp

theorem kr_of_neg {x : ℝ} (hx : x < 0) : kr x = -(1 / x ^ 2) := by
  unfold kr
  rw [abs_of_neg hx]
  have : x ≠ 0 := hx.ne
  field_simp

theorem kr_mul {r : ℝ} (hr : 0 < r) (x : ℝ) : kr (r * x) = kr x / r ^ 2 := by
  unfold kr
  rw [abs_mul, abs_of_pos hr]
  have : r ≠ 0 := hr.ne'
  by_cases hx : x = 0
  · simp [hx]
  · have : |x| ≠ 0 := abs_ne_zero.2 hx
    field_simp

/-- Acceleration of `u = q 0 - q 1` at the real configuration `(xu, xv)`. -/
def accU (m : Mass) (xu xv : ℝ) : ℝ :=
  -(m 0 + m 1) * kr xu + m 2 * (kr (xv - xu) - kr xv)

/-- Acceleration of `v = q 2 - q 1` at the real configuration `(xu, xv)`. -/
def accV (m : Mass) (xu xv : ℝ) : ℝ :=
  -(m 1 + m 2) * kr xv + m 0 * (kr (xu - xv) - kr xu)

theorem relField_real (m : Mass) (xu du xv dv : ℝ) :
    relField m ((xu : ℂ), (du : ℂ), (xv : ℂ), (dv : ℂ)) =
      ((du : ℂ), ((accU m xu xv : ℝ) : ℂ), (dv : ℂ), ((accV m xu xv : ℝ) : ℂ)) := by
  have h1 : kern ((xv : ℂ) - xu) = ((kr (xv - xu) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sub, kern_ofReal]
  have h2 : kern ((xu : ℂ) - xv) = ((kr (xu - xv) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sub, kern_ofReal]
  simp only [relField, h1, h2, kern_ofReal, accU, accV, Complex.real_smul]
  push_cast
  rfl

/-- Central-configuration condition in relative coordinates for a real collinear state. -/
def IsEulerCC (m : Mass) (xu xv lam : ℝ) : Prop :=
  xu ≠ 0 ∧ xv ≠ 0 ∧ xv ≠ xu ∧ accU m xu xv = -lam * xu ∧ accV m xu xv = -lam * xv

theorem isEulerCC_relField {m : Mass} {xu xv lam : ℝ} (h : IsEulerCC m xu xv lam) :
    (relField m ((xu : ℂ), 0, (xv : ℂ), 0)).2.1 = ((-lam * xu : ℝ) : ℂ) ∧
    (relField m ((xu : ℂ), 0, (xv : ℂ), 0)).2.2.2 = ((-lam * xv : ℝ) : ℂ) := by
  have := relField_real m xu 0 xv 0
  simp only [Complex.ofReal_zero] at this
  rw [this]
  exact ⟨by simp [h.2.2.2.1], by simp [h.2.2.2.2]⟩

/-! ### Existence of Euler configurations (intermediate value on the gap ratio) -/

/-- `λ` read from the equation of the pair `(A, B)` with gaps `1`, `s`, for ordered masses
`A, B, C`. -/
def eL1 (A B C s : ℝ) : ℝ := (A + B) + C / (1 + s) ^ 2 - C / s ^ 2

/-- `λ` read from the equation of the pair `(B, C)`. -/
def eL2 (A B C s : ℝ) : ℝ := (B + C) / s ^ 3 + A / (s * (1 + s) ^ 2) - A / s

theorem eF_eq {A B C s : ℝ} (hs : 0 < s) :
    eL1 A B C s - eL2 A B C s =
      (A + B) + C / (1 + s) ^ 2 - C / s ^ 2 - (B + C) / s ^ 3 + A * (2 + s) / (1 + s) ^ 2 := by
  have h1 : (1 + s) ≠ 0 := by positivity
  have h2 : s ≠ 0 := hs.ne'
  unfold eL1 eL2
  field_simp
  ring

theorem eF_neg_small {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ eL1 A B C s - eL2 A B C s < 0 := by
  set P := 3 * A + B + C with hP
  have hBC : 0 < B + C := by linarith
  have hP1 : 0 < P + 1 := by positivity
  set s := min 1 ((B + C) / (P + 1)) with hsdef
  have hs : 0 < s := lt_min one_pos (div_pos hBC hP1)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hs2 : s ≤ (B + C) / (P + 1) := min_le_right _ _
  refine ⟨s, hs, hs1, ?_⟩
  rw [eF_eq hs]
  have h1 : C / (1 + s) ^ 2 ≤ C := by
    apply div_le_self hC.le
    nlinarith
  have h2 : A * (2 + s) / (1 + s) ^ 2 ≤ 2 * A := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_pos hA hs, mul_pos hA (mul_pos hs hs)]
  have h3 : 0 ≤ C / s ^ 2 := by positivity
  have h4 : (B + C) / s ≤ (B + C) / s ^ 3 := by
    have : s ^ 3 ≤ s := by nlinarith [mul_pos hs hs]
    exact div_le_div_of_nonneg_left hBC.le (by positivity) this
  have h5 : P + 1 ≤ (B + C) / s := by
    rw [le_div_iff₀ hs]
    rw [le_div_iff₀ hP1] at hs2
    linarith
  linarith

theorem eF_pos_large {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    ∃ s : ℝ, 1 ≤ s ∧ 0 < eL1 A B C s - eL2 A B C s := by
  have hAB : 0 < A + B := by linarith
  set s := max 1 (2 * (B + 2 * C) / (A + B)) with hsdef
  have hs1 : 1 ≤ s := le_max_left _ _
  have hs : 0 < s := by linarith
  have hs2 : 2 * (B + 2 * C) / (A + B) ≤ s := le_max_right _ _
  refine ⟨s, hs1, ?_⟩
  rw [eF_eq hs]
  have h1 : 0 ≤ C / (1 + s) ^ 2 := by positivity
  have h2 : 0 ≤ A * (2 + s) / (1 + s) ^ 2 := by positivity
  have h3 : C / s ^ 2 ≤ C / s := by
    apply div_le_div_of_nonneg_left hC.le hs
    nlinarith
  have h4 : (B + C) / s ^ 3 ≤ (B + C) / s := by
    apply div_le_div_of_nonneg_left (by linarith) hs
    nlinarith [mul_pos hs hs]
  have h5 : (B + 2 * C) / s ≤ (A + B) / 2 := by
    rw [div_le_iff₀ hs]
    rw [div_le_iff₀ hAB] at hs2
    nlinarith
  have h6 : C / s + (B + C) / s = (B + 2 * C) / s := by ring
  linarith

theorem euler_ivt {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    ∃ s : ℝ, 0 < s ∧ eL1 A B C s = eL2 A B C s := by
  obtain ⟨s₁, hs₁, hs₁1, hF₁⟩ := eF_neg_small hA hB hC
  obtain ⟨s₂, hs₂1, hF₂⟩ := eF_pos_large hA hB hC
  have hle : s₁ ≤ s₂ := hs₁1.trans hs₂1
  have hcont : ContinuousOn (fun s => eL1 A B C s - eL2 A B C s) (Icc s₁ s₂) := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le hs₁ hs.1
    have h1 : (1 + s) ≠ 0 := by positivity
    have h2 : s ≠ 0 := hs0.ne'
    unfold eL1 eL2
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  obtain ⟨s, hs, hz⟩ := intermediate_value_Icc hle hcont
    (show (0 : ℝ) ∈ Icc _ _ from ⟨hF₁.le, hF₂.le⟩)
  exact ⟨s, lt_of_lt_of_le hs₁ hs.1, by simpa [sub_eq_zero] using hz⟩

theorem eL_pos {A B C s : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hs : 0 < s)
    (h : eL1 A B C s = eL2 A B C s) : 0 < eL1 A B C s := by
  have key : (A * B + A * C * (1 + s)) * eL1 A B C s +
      (B * C * s ^ 2 + A * C * (1 + s) * s) * eL2 A B C s =
      (A + B + C) * (A * B + B * C / s + A * C / (1 + s)) := by
    have h1 : (1 + s) ≠ 0 := by positivity
    have h2 : s ≠ 0 := hs.ne'
    unfold eL1 eL2
    field_simp
    ring
  rw [← h] at key
  have hw : 0 < (A * B + A * C * (1 + s)) + (B * C * s ^ 2 + A * C * (1 + s) * s) := by positivity
  have hr : 0 < (A + B + C) * (A * B + B * C / s + A * C / (1 + s)) := by positivity
  by_contra hneg
  have hneg := not_lt.mp hneg
  nlinarith

/-- Body `i` is strictly between the other two on the real line (either orientation), in the
relative coordinates `xu = q 0 - q 1`, `xv = q 2 - q 1`. -/
def EulerMid : Fin 3 → ℝ → ℝ → Prop
  | 0, xu, xv => (0 < xu ∧ xu < xv) ∨ (xv < xu ∧ xu < 0)
  | 1, xu, xv => (xu < 0 ∧ 0 < xv) ∨ (xv < 0 ∧ 0 < xu)
  | 2, xu, xv => (0 < xv ∧ xv < xu) ∨ (xu < xv ∧ xv < 0)

theorem euler_exists_mid1 {m : Mass} (hm : PositiveMass m) :
    ∃ xu xv lam : ℝ, xu < 0 ∧ 0 < xv ∧ 0 < lam ∧ IsEulerCC m xu xv lam := by
  obtain ⟨s, hs, hE⟩ := euler_ivt (hm 0) (hm 1) (hm 2)
  have hpos := eL_pos (hm 0) (hm 1) (hm 2) hs hE
  have h1 : 0 < 1 + s := by positivity
  have hk1 : kr (-1) = -1 := by rw [kr_of_neg (by norm_num)]; norm_num
  have hk2 : kr (s - -1) = 1 / (1 + s) ^ 2 := by
    rw [show s - -1 = 1 + s by ring]; exact kr_of_pos h1
  have hk3 : kr s = 1 / s ^ 2 := kr_of_pos hs
  have hk4 : kr (-1 - s) = -(1 / (1 + s) ^ 2) := by
    rw [show (-1 - s) = -(1 + s) by ring, kr_neg, kr_of_pos h1]
  refine ⟨-1, s, eL1 (m 0) (m 1) (m 2) s, by norm_num, hs, hpos,
    by norm_num, hs.ne', by linarith, ?_, ?_⟩
  · unfold accU
    rw [hk1, hk2, hk3]
    unfold eL1
    ring
  · unfold accV
    rw [hk3, hk4, hk1, hE]
    unfold eL2
    field_simp
    ring

theorem euler_exists_mid0 {m : Mass} (hm : PositiveMass m) :
    ∃ xu xv lam : ℝ, 0 < xu ∧ xu < xv ∧ 0 < lam ∧ IsEulerCC m xu xv lam := by
  obtain ⟨s, hs, hE⟩ := euler_ivt (hm 1) (hm 0) (hm 2)
  have hpos := eL_pos (hm 1) (hm 0) (hm 2) hs hE
  have h1 : 0 < 1 + s := by positivity
  have hk1 : kr 1 = 1 := by rw [kr_of_pos (by norm_num)]; norm_num
  have hk2 : kr (1 + s - 1) = 1 / s ^ 2 := by
    rw [show 1 + s - 1 = s by ring]; exact kr_of_pos hs
  have hk3 : kr (1 + s) = 1 / (1 + s) ^ 2 := kr_of_pos h1
  have hk4 : kr (1 - (1 + s)) = -(1 / s ^ 2) := by
    rw [show 1 - (1 + s) = -s by ring, kr_neg, kr_of_pos hs]
  refine ⟨1, 1 + s, eL1 (m 1) (m 0) (m 2) s, by norm_num, by linarith, hpos,
    by norm_num, by linarith, by linarith, ?_, ?_⟩
  · unfold accU
    rw [hk1, hk2, hk3]
    unfold eL1
    ring
  · unfold accV
    rw [hk3, hk4, hk1]
    have : eL1 (m 1) (m 0) (m 2) s * (1 + s) =
        eL1 (m 1) (m 0) (m 2) s + s * eL2 (m 1) (m 0) (m 2) s := by rw [← hE]; ring
    unfold eL1 eL2 at this
    have h2 : s ≠ 0 := hs.ne'
    have h3 : (1 + s) ≠ 0 := h1.ne'
    unfold eL1
    field_simp at this ⊢
    nlinarith [this]

theorem euler_exists_mid2 {m : Mass} (hm : PositiveMass m) :
    ∃ xu xv lam : ℝ, 0 < xv ∧ xv < xu ∧ 0 < lam ∧ IsEulerCC m xu xv lam := by
  obtain ⟨s, hs, hE⟩ := euler_ivt (hm 1) (hm 2) (hm 0)
  have hpos := eL_pos (hm 1) (hm 2) (hm 0) hs hE
  have h1 : 0 < 1 + s := by positivity
  have hk1 : kr 1 = 1 := by rw [kr_of_pos (by norm_num)]; norm_num
  have hk2 : kr (1 + s - 1) = 1 / s ^ 2 := by
    rw [show 1 + s - 1 = s by ring]; exact kr_of_pos hs
  have hk3 : kr (1 + s) = 1 / (1 + s) ^ 2 := kr_of_pos h1
  have hk4 : kr (1 - (1 + s)) = -(1 / s ^ 2) := by
    rw [show 1 - (1 + s) = -s by ring, kr_neg, kr_of_pos hs]
  refine ⟨1 + s, 1, eL1 (m 1) (m 2) (m 0) s, by norm_num, by linarith, hpos,
    by linarith, by norm_num, by linarith, ?_, ?_⟩
  · unfold accU
    rw [hk3, hk4, hk1]
    have : eL1 (m 1) (m 2) (m 0) s * (1 + s) =
        eL1 (m 1) (m 2) (m 0) s + s * eL2 (m 1) (m 2) (m 0) s := by rw [← hE]; ring
    unfold eL1 eL2 at this
    have h2 : s ≠ 0 := hs.ne'
    have h3 : (1 + s) ≠ 0 := h1.ne'
    unfold eL1
    field_simp at this ⊢
    nlinarith [this]
  · unfold accV
    rw [hk1, hk2, hk3]
    unfold eL1
    ring

/-- **Deliverable 1.** For positive masses and any prescribed middle body `i` there is a real
collinear central configuration in relative coordinates with body `i` strictly in the middle
and `λ > 0`. -/
theorem euler_exists {m : Mass} (hm : PositiveMass m) (i : Fin 3) :
    ∃ xu xv lam : ℝ, 0 < lam ∧ IsEulerCC m xu xv lam ∧ EulerMid i xu xv := by
  fin_cases i
  · obtain ⟨xu, xv, lam, h1, h2, h3, h4⟩ := euler_exists_mid0 hm
    exact ⟨xu, xv, lam, h3, h4, Or.inl ⟨h1, h2⟩⟩
  · obtain ⟨xu, xv, lam, h1, h2, h3, h4⟩ := euler_exists_mid1 hm
    exact ⟨xu, xv, lam, h3, h4, Or.inl ⟨h1, h2⟩⟩
  · obtain ⟨xu, xv, lam, h1, h2, h3, h4⟩ := euler_exists_mid2 hm
    exact ⟨xu, xv, lam, h3, h4, Or.inl ⟨h1, h2⟩⟩

/-! ### Transverse linearization: the matrix `Mx`, `T`, `κ` -/

/-- Entries of the real matrix `Mx` (derivative of the accelerations in imaginary directions). -/
def mxA (m : Mass) (xu xv : ℝ) : ℝ := -(m 0 + m 1) / |xu| ^ 3 - m 2 / |xv - xu| ^ 3

def mxB (m : Mass) (xu xv : ℝ) : ℝ := m 2 / |xv - xu| ^ 3 - m 2 / |xv| ^ 3

def mxC (m : Mass) (xu xv : ℝ) : ℝ := m 0 / |xu - xv| ^ 3 - m 0 / |xu| ^ 3

def mxD (m : Mass) (xu xv : ℝ) : ℝ := -(m 1 + m 2) / |xv| ^ 3 - m 0 / |xu - xv| ^ 3

/-- `T = (m0+m1)/|xu|³ + (m1+m2)/|xv|³ + (m0+m2)/|xu-xv|³`. -/
def Tsum (m : Mass) (xu xv : ℝ) : ℝ :=
  (m 0 + m 1) / |xu| ^ 3 + (m 1 + m 2) / |xv| ^ 3 + (m 0 + m 2) / |xu - xv| ^ 3

/-- The transverse eigenvalue is `-κ` with `κ = T - λ`. -/
def kappa (m : Mass) (xu xv lam : ℝ) : ℝ := Tsum m xu xv - lam

/-- The explicit transverse eigenvector `n = (nu, nv)`: mass-orthogonal to `(xu, xv)`. -/
def eulerNu (m : Mass) (xu xv : ℝ) : ℝ := m 2 * (m 0 + m 1) * xv - m 0 * m 2 * xu

def eulerNv (m : Mass) (xu xv : ℝ) : ℝ := -(m 0 * (m 1 + m 2) * xu - m 0 * m 2 * xv)

/-- The mass inner product of two relative vectors (twice the centred inertia form times `M`). -/
def massForm (m : Mass) (xu xv nu nv : ℝ) : ℝ :=
  m 0 * m 1 * xu * nu + m 1 * m 2 * xv * nv + m 0 * m 2 * (xu - xv) * (nu - nv)

theorem mx_apply_u (m : Mass) (xu xv : ℝ) :
    mxA m xu xv * xu + mxB m xu xv * xv = accU m xu xv := by
  unfold mxA mxB accU kr
  ring

theorem mx_apply_v (m : Mass) (xu xv : ℝ) :
    mxC m xu xv * xu + mxD m xu xv * xv = accV m xu xv := by
  have h : |xv - xu| = |xu - xv| := abs_sub_comm _ _
  unfold mxC mxD accV kr
  ring

theorem massForm_eulerN (m : Mass) (xu xv : ℝ) :
    massForm m xu xv (eulerNu m xu xv) (eulerNv m xu xv) = 0 := by
  unfold massForm eulerNu eulerNv
  ring

theorem eulerN_ne_zero {m : Mass} (hm : PositiveMass m) {xu xv : ℝ} (hxv : xv ≠ 0) :
    eulerNu m xu xv ≠ 0 ∨ eulerNv m xu xv ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  unfold eulerNu at h1
  unfold eulerNv at h2
  have m0 := hm 0
  have m1 := hm 1
  have m2 := hm 2
  have e1 : (m 0 + m 1) * xv = m 0 * xu := by
    have : m 2 * ((m 0 + m 1) * xv - m 0 * xu) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h m2.ne'
    · linarith
  have e2 : (m 1 + m 2) * xu = m 2 * xv := by
    have : m 0 * ((m 1 + m 2) * xu - m 2 * xv) = 0 := by linear_combination -h2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h m0.ne'
    · linarith
  have e3 : (m 1 * (m 0 + m 1 + m 2)) * xv = 0 := by
    linear_combination (m 1 + m 2) * e1 + m 0 * e2
  rcases mul_eq_zero.1 e3 with h | h
  · have : 0 < m 1 * (m 0 + m 1 + m 2) := by positivity
    linarith
  · exact hxv h

/-- **Deliverable 2 (eigenvector).** At an Euler configuration, `n = (nu, nv)` is an
eigenvector of `Mx` with eigenvalue `-κ`, `κ = T - λ`. -/
theorem euler_eigen {m : Mass} {xu xv lam : ℝ} (h : IsEulerCC m xu xv lam) :
    mxA m xu xv * eulerNu m xu xv + mxB m xu xv * eulerNv m xu xv =
      -(kappa m xu xv lam) * eulerNu m xu xv ∧
    mxC m xu xv * eulerNu m xu xv + mxD m xu xv * eulerNv m xu xv =
      -(kappa m xu xv lam) * eulerNv m xu xv := by
  have hU : mxA m xu xv * xu + mxB m xu xv * xv = -lam * xu := by
    rw [mx_apply_u]; exact h.2.2.2.1
  have hV : mxC m xu xv * xu + mxD m xu xv * xv = -lam * xv := by
    rw [mx_apply_v]; exact h.2.2.2.2
  have habs : |xv - xu| = |xu - xv| := abs_sub_comm _ _
  unfold mxA mxB at hU
  unfold mxC mxD at hV
  unfold mxA mxB mxC mxD
  unfold kappa Tsum eulerNu eulerNv
  simp only [habs] at hU hV ⊢
  constructor
  · linear_combination (m 0 * m 2) * hU - (m 2 * (m 0 + m 1)) * hV
  · linear_combination (m 0 * (m 1 + m 2)) * hU - (m 0 * m 2) * hV

/-! ### `κ > λ` -/

theorem kappa_abstract {A B C d1 d2 lam : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hd1 : 0 < d1) (hd2 : 0 < d2)
    (h : lam * (d1 + d2) = (A + C) / (d1 + d2) ^ 2 + B * (1 / d1 ^ 2 + 1 / d2 ^ 2)) :
    2 * lam < (A + B) / d1 ^ 3 + (B + C) / d2 ^ 3 + (A + C) / (d1 + d2) ^ 3 := by
  have hs : 0 < d1 + d2 := by positivity
  have hlam : lam = ((A + C) / (d1 + d2) ^ 2 + B * (1 / d1 ^ 2 + 1 / d2 ^ 2)) / (d1 + d2) := by
    rw [eq_div_iff hs.ne']; exact h
  have h1 : 1 / (d1 + d2) ^ 3 < 1 / d1 ^ 3 := by
    apply one_div_lt_one_div_of_lt (by positivity)
    apply pow_lt_pow_left₀ (by linarith) hd1.le (by norm_num)
  have h2 : 1 / (d1 + d2) ^ 3 < 1 / d2 ^ 3 := by
    apply one_div_lt_one_div_of_lt (by positivity)
    apply pow_lt_pow_left₀ (by linarith) hd2.le (by norm_num)
  have h3 : 0 ≤ 1 / d1 ^ 3 + 1 / d2 ^ 3 - 2 * (1 / d1 ^ 2 + 1 / d2 ^ 2) / (d1 + d2) := by
    have : 1 / d1 ^ 3 + 1 / d2 ^ 3 - 2 * (1 / d1 ^ 2 + 1 / d2 ^ 2) / (d1 + d2) =
        (d1 - d2) ^ 2 * (d1 ^ 2 + d1 * d2 + d2 ^ 2) / (d1 ^ 3 * d2 ^ 3 * (d1 + d2)) := by
      field_simp
      ring
    rw [this]
    positivity
  have key : (A + B) / d1 ^ 3 + (B + C) / d2 ^ 3 + (A + C) / (d1 + d2) ^ 3 - 2 * lam =
      A * (1 / d1 ^ 3 - 1 / (d1 + d2) ^ 3) + C * (1 / d2 ^ 3 - 1 / (d1 + d2) ^ 3) +
        B * (1 / d1 ^ 3 + 1 / d2 ^ 3 - 2 * (1 / d1 ^ 2 + 1 / d2 ^ 2) / (d1 + d2)) := by
    rw [hlam]
    field_simp
    ring
  have p1 := mul_pos hA (sub_pos.2 h1)
  have p2 := mul_pos hC (sub_pos.2 h2)
  have p3 := mul_nonneg hB.le h3
  linarith

theorem isEulerCC_neg {m : Mass} {xu xv lam : ℝ} (h : IsEulerCC m xu xv lam) :
    IsEulerCC m (-xu) (-xv) lam := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have e1 : accU m (-xu) (-xv) = -accU m xu xv := by
    unfold accU
    rw [show -xv - -xu = -(xv - xu) by ring, kr_neg, kr_neg, kr_neg]
    ring
  have e2 : accV m (-xu) (-xv) = -accV m xu xv := by
    unfold accV
    rw [show -xu - -xv = -(xu - xv) by ring, kr_neg, kr_neg, kr_neg]
    ring
  refine ⟨neg_ne_zero.2 h1, neg_ne_zero.2 h2, ?_, ?_, ?_⟩
  · intro e; exact h3 (by linarith)
  · rw [e1, h4]; ring
  · rw [e2, h5]; ring

theorem Tsum_neg (m : Mass) (xu xv : ℝ) : Tsum m (-xu) (-xv) = Tsum m xu xv := by
  unfold Tsum
  rw [show -xu - -xv = -(xu - xv) by ring, abs_neg, abs_neg, abs_neg]

theorem kappa_gt_mid1 {m : Mass} (hm : PositiveMass m) {xu xv lam : ℝ}
    (h : IsEulerCC m xu xv lam) (hu : xu < 0) (hv : 0 < xv) : lam < kappa m xu xv lam := by
  obtain ⟨-, -, -, h4, h5⟩ := h
  have hpair : accU m xu xv - accV m xu xv = -lam * (xu - xv) := by rw [h4, h5]; ring
  have k1 : kr xu = -(1 / xu ^ 2) := kr_of_neg hu
  have k2 : kr xv = 1 / xv ^ 2 := kr_of_pos hv
  have k3 : kr (xv - xu) = 1 / (xv - xu) ^ 2 := kr_of_pos (by linarith)
  have k4 : kr (xu - xv) = -(1 / (xv - xu) ^ 2) := by
    rw [show xu - xv = -(xv - xu) by ring, kr_neg, k3]
  unfold accU accV at hpair
  rw [k1, k2, k3, k4] at hpair
  have hr := kappa_abstract (A := m 0) (B := m 1) (C := m 2) (d1 := -xu) (d2 := xv) (lam := lam)
    (hm 0) (hm 1) (hm 2) (by linarith) hv (by
      have e : (-xu + xv) = xv - xu := by ring
      rw [e, show (-xu) ^ 2 = xu ^ 2 by ring]
      have h0 : xv - xu ≠ 0 := by linarith
      have h1 : xu ≠ 0 := hu.ne
      have h2 : xv ≠ 0 := hv.ne'
      field_simp at hpair ⊢
      linarith)
  have a1 : |xu| = -xu := abs_of_neg hu
  have a2 : |xv| = xv := abs_of_pos hv
  have a3 : |xu - xv| = -xu + xv := by rw [abs_of_neg (by linarith)]; ring
  unfold kappa Tsum
  rw [a1, a2, a3]
  linarith

theorem kappa_gt_mid0 {m : Mass} (hm : PositiveMass m) {xu xv lam : ℝ}
    (h : IsEulerCC m xu xv lam) (hu : 0 < xu) (huv : xu < xv) : lam < kappa m xu xv lam := by
  obtain ⟨-, -, -, h4, h5⟩ := h
  have hv : 0 < xv := by linarith
  have k1 : kr xu = 1 / xu ^ 2 := kr_of_pos hu
  have k2 : kr xv = 1 / xv ^ 2 := kr_of_pos hv
  have k3 : kr (xv - xu) = 1 / (xv - xu) ^ 2 := kr_of_pos (by linarith)
  have k4 : kr (xu - xv) = -(1 / (xv - xu) ^ 2) := by
    rw [show xu - xv = -(xv - xu) by ring, kr_neg, k3]
  unfold accV at h5
  rw [k1, k2, k4] at h5
  have hr := kappa_abstract (A := m 1) (B := m 0) (C := m 2) (d1 := xu) (d2 := xv - xu)
    (lam := lam) (hm 1) (hm 0) (hm 2) hu (by linarith) (by
      rw [show xu + (xv - xu) = xv by ring]
      have h0 : xv - xu ≠ 0 := by linarith
      have h1 : xu ≠ 0 := hu.ne'
      have h2 : xv ≠ 0 := hv.ne'
      field_simp at h5 ⊢
      linarith)
  have a1 : |xu| = xu := abs_of_pos hu
  have a2 : |xv| = xv := abs_of_pos hv
  have a3 : |xu - xv| = xv - xu := by rw [abs_of_neg (by linarith)]; ring
  rw [show xu + (xv - xu) = xv by ring] at hr
  have e : (m 1 + m 0) / xu ^ 3 + (m 0 + m 2) / (xv - xu) ^ 3 + (m 1 + m 2) / xv ^ 3 =
      (m 0 + m 1) / xu ^ 3 + (m 1 + m 2) / xv ^ 3 + (m 0 + m 2) / (xv - xu) ^ 3 := by ring
  unfold kappa Tsum
  rw [a1, a2, a3]
  linarith

theorem kappa_gt_mid2 {m : Mass} (hm : PositiveMass m) {xu xv lam : ℝ}
    (h : IsEulerCC m xu xv lam) (hv : 0 < xv) (hvu : xv < xu) : lam < kappa m xu xv lam := by
  obtain ⟨-, -, -, h4, h5⟩ := h
  have hu : 0 < xu := by linarith
  have k1 : kr xu = 1 / xu ^ 2 := kr_of_pos hu
  have k2 : kr xv = 1 / xv ^ 2 := kr_of_pos hv
  have k3 : kr (xv - xu) = -(1 / (xu - xv) ^ 2) := by
    rw [show xv - xu = -(xu - xv) by ring, kr_neg, kr_of_pos (by linarith)]
  unfold accU at h4
  rw [k1, k2, k3] at h4
  have hr := kappa_abstract (A := m 1) (B := m 2) (C := m 0) (d1 := xv) (d2 := xu - xv)
    (lam := lam) (hm 1) (hm 2) (hm 0) hv (by linarith) (by
      rw [show xv + (xu - xv) = xu by ring]
      have h0 : xu - xv ≠ 0 := by linarith
      have h1 : xu ≠ 0 := hu.ne'
      have h2 : xv ≠ 0 := hv.ne'
      field_simp at h4 ⊢
      linarith)
  have a1 : |xu| = xu := abs_of_pos hu
  have a2 : |xv| = xv := abs_of_pos hv
  have a3 : |xu - xv| = xu - xv := abs_of_pos (by linarith)
  rw [show xv + (xu - xv) = xu by ring] at hr
  have e : (m 1 + m 2) / xv ^ 3 + (m 2 + m 0) / (xu - xv) ^ 3 + (m 1 + m 0) / xu ^ 3 =
      (m 0 + m 1) / xu ^ 3 + (m 1 + m 2) / xv ^ 3 + (m 0 + m 2) / (xu - xv) ^ 3 := by ring
  unfold kappa Tsum
  rw [a1, a2, a3]
  linarith

/-- **Deliverable 2 (`κ > λ`).** For all positive masses and every real collinear central
configuration, `κ = T - λ > λ`. -/
theorem kappa_gt {m : Mass} (hm : PositiveMass m) {xu xv lam : ℝ}
    (h : IsEulerCC m xu xv lam) : lam < kappa m xu xv lam := by
  have hu := h.1
  have hv := h.2.1
  have huv := h.2.2.1
  have hneg : lam < kappa m (-xu) (-xv) lam → lam < kappa m xu xv lam := by
    unfold kappa; rw [Tsum_neg]; exact id
  have hn := isEulerCC_neg h
  rcases lt_or_gt_of_ne hu with hu0 | hu0 <;> rcases lt_or_gt_of_ne hv with hv0 | hv0
  · -- xu < 0, xv < 0
    apply hneg
    rcases lt_or_gt_of_ne huv with h1 | h1
    · exact kappa_gt_mid0 hm hn (by linarith) (by linarith)
    · exact kappa_gt_mid2 hm hn (by linarith) (by linarith)
  · exact kappa_gt_mid1 hm h hu0 hv0
  · exact hneg (kappa_gt_mid1 hm hn (by linarith) (by linarith))
  · rcases lt_or_gt_of_ne huv with h1 | h1
    · exact kappa_gt_mid2 hm h hv0 (by linarith)
    · exact kappa_gt_mid0 hm h hu0 (by linarith)

/-! ### Angular momentum of the centred reconstruction -/

/-- Centre of mass shift: `q 1 = -(m 0 u + m 2 v)/M`. -/
def centreOf (m : Mass) (u v : ℂ) : ℂ :=
  -(((m 0 + m 1 + m 2)⁻¹ : ℝ) • ((m 0 : ℝ) • u + (m 2 : ℝ) • v))

/-- Centred reconstruction `q 1 = centreOf`, `q 0 = q 1 + u`, `q 2 = q 1 + v`. -/
def eulerRecon (m : Mass) (u v : ℂ) : State := ![centreOf m u v + u, centreOf m u v, centreOf m u v + v]

theorem centreOf_re (m : Mass) (u v : ℂ) :
    (centreOf m u v).re = -((m 0 + m 1 + m 2)⁻¹ * (m 0 * u.re + m 2 * v.re)) := by
  simp only [centreOf, Complex.neg_re, Complex.smul_re, Complex.add_re, smul_eq_mul]

theorem centreOf_im (m : Mass) (u v : ℂ) :
    (centreOf m u v).im = -((m 0 + m 1 + m 2)⁻¹ * (m 0 * u.im + m 2 * v.im)) := by
  simp only [centreOf, Complex.neg_im, Complex.smul_im, Complex.add_im, smul_eq_mul]

theorem eulerRecon_centred (m : Mass) (hm : PositiveMass m) (u v : ℂ) :
    ∑ i : Body, (m i) • eulerRecon m u v i = 0 := by
  have hM : (m 0 + m 1 + m 2) ≠ 0 := by have := hm 0; have := hm 1; have := hm 2; positivity
  apply Complex.ext
  · simp only [Fin.sum_univ_three, eulerRecon, Complex.add_re, Complex.smul_re, smul_eq_mul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Complex.add_re, centreOf_re]
    simp
    field_simp
    ring
  · simp only [Fin.sum_univ_three, eulerRecon, Complex.add_im, Complex.smul_im, smul_eq_mul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Complex.add_im, centreOf_im]
    simp
    field_simp
    ring

theorem angular_formula (m : Mass) (hm : PositiveMass m) (xu xv nu nv R R' z z' η : ℝ) :
    angularMomentum m
      (eulerRecon m (((R * xu : ℝ) : ℂ) + Complex.I * ((η * z * nu : ℝ) : ℂ))
        (((R * xv : ℝ) : ℂ) + Complex.I * ((η * z * nv : ℝ) : ℂ)))
      (eulerRecon m (((R' * xu : ℝ) : ℂ) + Complex.I * ((η * z' * nu : ℝ) : ℂ))
        (((R' * xv : ℝ) : ℂ) + Complex.I * ((η * z' * nv : ℝ) : ℂ))) =
    η * (R * z' - R' * z) / (m 0 + m 1 + m 2) * massForm m xu xv nu nv := by
  have hM : (m 0 + m 1 + m 2) ≠ 0 := by have := hm 0; have := hm 1; have := hm 2; positivity
  unfold angularMomentum
  simp only [Fin.sum_univ_three, eulerRecon, massForm, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Complex.add_re, Complex.add_im, centreOf_re, centreOf_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im]
  field_simp
  ring


/-- **Deliverable 2 (angular momentum).** The reconstruction from
`(R xu + i η z nu, Ṙ xu + i η ż nu, R xv + i η z nv, Ṙ xv + i η ż nv)` has exactly zero angular
momentum, for all real `R, Ṙ, z, ż, η`. -/
theorem angular_zero_euler (m : Mass) (hm : PositiveMass m) (xu xv R R' z z' η : ℝ) :
    angularMomentum m
      (eulerRecon m (((R * xu : ℝ) : ℂ) + Complex.I * ((η * z * eulerNu m xu xv : ℝ) : ℂ))
        (((R * xv : ℝ) : ℂ) + Complex.I * ((η * z * eulerNv m xu xv : ℝ) : ℂ)))
      (eulerRecon m (((R' * xu : ℝ) : ℂ) + Complex.I * ((η * z' * eulerNu m xu xv : ℝ) : ℂ))
        (((R' * xv : ℝ) : ℂ) + Complex.I * ((η * z' * eulerNv m xu xv : ℝ) : ℂ))) = 0 := by
  rw [angular_formula m hm, massForm_eulerN, mul_zero]

/-! ### The homothetic radial reference -/

/-- A homothetic radial reference: `R > 0`, `R̈ = -λ/R²`, energy integral `Ṙ²/2 - λ/R = -e`,
and `R → 0` at both ends of the finite interval `(t₀, t₁)`. -/
def IsHomRef (lam e t₀ t₁ : ℝ) (R R' : ℝ → ℝ) : Prop :=
  t₀ < t₁ ∧
    (∀ t ∈ Ioo t₀ t₁, 0 < R t ∧ HasDerivAt R (R' t) t ∧
      HasDerivAt R' (-lam / R t ^ 2) t ∧ R' t ^ 2 / 2 - lam / R t = -e) ∧
    Tendsto R (𝓝[>] t₀) (𝓝 0) ∧ Tendsto R (𝓝[<] t₁) (𝓝 0)

/-- The cycloid clock `τ(θ) = c (θ - sin θ)`. -/
def cycTau (c θ : ℝ) : ℝ := c * (θ - Real.sin θ)

theorem cycTau_hasDerivAt (c θ : ℝ) : HasDerivAt (cycTau c) (c * (1 - Real.cos θ)) θ := by
  have h := ((hasDerivAt_id θ).sub (Real.hasDerivAt_sin θ)).const_mul c
  have h2 : HasDerivAt (fun y : ℝ => c * (y - Real.sin y)) (c * (1 - Real.cos θ)) θ := by
    simpa using h
  exact h2

theorem cycTau_continuous (c : ℝ) : Continuous (cycTau c) := by
  unfold cycTau; fun_prop

theorem cycTau_strictMonoOn {c : ℝ} (hc : 0 < c) : StrictMonoOn (cycTau c) (Icc 0 (2 * Real.pi)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (cycTau_continuous c).continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(cycTau_hasDerivAt c x).deriv]
  have h1 : Real.cos x < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one x) (fun h => ?_)
    have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hx.1, Real.pi_pos]) hx.2).1 h
    linarith [hx.1]
  exact mul_pos hc (by linarith)

theorem cyc_exists {lam e : ℝ} (hlam : 0 < lam) (he : 0 < e) :
    ∃ t₀ t₁ : ℝ, ∃ R R' : ℝ → ℝ, IsHomRef lam e t₀ t₁ R R' := by
  set a : ℝ := lam / (2 * e) with hadef
  have ha : 0 < a := by positivity
  set c : ℝ := Real.sqrt (a ^ 3 / lam) with hcdef
  have hc : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hc2 : c ^ 2 * lam = a ^ 3 := by
    rw [hcdef, Real.sq_sqrt (by positivity)]; field_simp
  set τ := cycTau c with hτ
  have hpi := Real.pi_pos
  have hsm : StrictMonoOn τ (Icc 0 (2 * Real.pi)) := cycTau_strictMonoOn hc
  have hτ0 : τ 0 = 0 := by simp [hτ, cycTau]
  have hτ2 : τ (2 * Real.pi) = c * (2 * Real.pi) := by
    simp [hτ, cycTau, Real.sin_two_pi]
  set T := c * (2 * Real.pi) with hT
  have hTpos : 0 < T := by positivity
  set θ : ℝ → ℝ := fun t => Function.invFunOn τ (Icc 0 (2 * Real.pi)) t with hθdef
  have hmem : ∀ t ∈ Icc 0 T, θ t ∈ Icc 0 (2 * Real.pi) ∧ τ (θ t) = t := by
    intro t ht
    have := intermediate_value_Icc (by positivity : (0:ℝ) ≤ 2 * Real.pi)
      (cycTau_continuous c).continuousOn (show t ∈ Icc (τ 0) (τ (2 * Real.pi)) by
        rw [hτ0, hτ2]; exact ht)
    obtain ⟨φ, hφ, hφt⟩ := this
    exact Function.invFunOn_pos ⟨φ, hφ, hφt⟩
  have hθτ : ∀ φ ∈ Icc 0 (2 * Real.pi), θ (τ φ) = φ := by
    intro φ hφ
    have hτφ : τ φ ∈ Icc 0 T := by
      have h1 := hsm.monotoneOn ⟨le_refl 0, by positivity⟩ hφ hφ.1
      have h2 := hsm.monotoneOn hφ ⟨by positivity, le_refl _⟩ hφ.2
      rw [hτ0] at h1; rw [hτ2] at h2
      exact ⟨h1, h2⟩
    obtain ⟨h1, h2⟩ := hmem _ hτφ
    exact hsm.injOn h1 hφ h2
  have hθ0 : θ 0 = 0 := by
    have := hθτ 0 ⟨le_refl 0, by positivity⟩
    rwa [hτ0] at this
  have hθT : θ T = 2 * Real.pi := by
    have := hθτ (2 * Real.pi) ⟨by positivity, le_refl _⟩
    rwa [hτ2] at this
  have hθmono : MonotoneOn θ (Icc 0 T) := by
    intro t1 h1 t2 h2 h12
    by_contra hlt
    have hlt := not_le.1 hlt
    have := hsm (hmem t2 h2).1 (hmem t1 h1).1 hlt
    rw [(hmem t1 h1).2, (hmem t2 h2).2] at this
    linarith
  have hθint : ∀ t ∈ Ioo 0 T, θ t ∈ Ioo 0 (2 * Real.pi) := by
    intro t ht
    obtain ⟨h1, h2⟩ := hmem t ⟨ht.1.le, ht.2.le⟩
    refine ⟨lt_of_le_of_ne h1.1 (fun h => ?_), lt_of_le_of_ne h1.2 (fun h => ?_)⟩
    · rw [← h, hτ0] at h2; linarith [ht.1]
    · rw [h, hτ2] at h2; linarith [ht.2]
  have hτint : ∀ φ ∈ Ioo 0 (2 * Real.pi), τ φ ∈ Ioo 0 T := by
    intro φ hφ
    have h1 := hsm ⟨le_refl 0, by positivity⟩ ⟨hφ.1.le, hφ.2.le⟩ hφ.1
    have h2 := hsm ⟨hφ.1.le, hφ.2.le⟩ ⟨by positivity, le_refl _⟩ hφ.2
    rw [hτ0] at h1; rw [hτ2] at h2
    exact ⟨h1, h2⟩
  have himg : θ '' Icc 0 T = Icc 0 (2 * Real.pi) := by
    ext φ
    constructor
    · rintro ⟨t, ht, rfl⟩; exact (hmem t ht).1
    · intro hφ
      refine ⟨τ φ, ?_, hθτ φ hφ⟩
      have h1 := hsm.monotoneOn ⟨le_refl 0, by positivity⟩ hφ hφ.1
      have h2 := hsm.monotoneOn hφ ⟨by positivity, le_refl _⟩ hφ.2
      rw [hτ0] at h1; rw [hτ2] at h2
      exact ⟨h1, h2⟩
  have himg' : θ '' Ioo 0 T = Ioo 0 (2 * Real.pi) := by
    ext φ
    constructor
    · rintro ⟨t, ht, rfl⟩; exact hθint t ht
    · intro hφ
      exact ⟨τ φ, hτint φ hφ, hθτ φ ⟨hφ.1.le, hφ.2.le⟩⟩
  have hcont : ∀ t ∈ Ioo 0 T, ContinuousAt θ t := by
    intro t ht
    apply continuousAt_of_monotoneOn_of_image_mem_nhds (s := Ioo 0 T)
      (hθmono.mono Ioo_subset_Icc_self) (Ioo_mem_nhds ht.1 ht.2)
    rw [himg']
    exact Ioo_mem_nhds (hθint t ht).1 (hθint t ht).2
  have hθd : ∀ t ∈ Ioo 0 T,
      HasDerivAt θ (c * (1 - Real.cos (θ t)))⁻¹ t := by
    intro t ht
    apply HasDerivAt.of_local_left_inverse (f := τ) (hcont t ht)
    · exact cycTau_hasDerivAt c (θ t)
    · have := (hθint t ht)
      have h1 : Real.cos (θ t) < 1 := by
        refine lt_of_le_of_ne (Real.cos_le_one _) (fun h => ?_)
        have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [this.1]) this.2).1 h
        linarith [(hθint t ht).1]
      exact (mul_pos hc (by linarith)).ne'
    · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
      exact (hmem y ⟨hy.1.le, hy.2.le⟩).2
  have hcosθ : ∀ t ∈ Ioo 0 T, 0 < 1 - Real.cos (θ t) := by
    intro t ht
    have h := hθint t ht
    have h1 : Real.cos (θ t) < 1 := by
      refine lt_of_le_of_ne (Real.cos_le_one _) (fun h' => ?_)
      have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [h.1]) h.2).1 h'
      linarith [h.1]
    linarith
  refine ⟨0, T, fun t => a * (1 - Real.cos (θ t)),
    fun t => a * Real.sin (θ t) / (c * (1 - Real.cos (θ t))), hTpos, ?_, ?_, ?_⟩
  · intro t ht
    have hu := hcosθ t ht
    have hd := hθd t ht
    have hcu : c * (1 - Real.cos (θ t)) ≠ 0 := (mul_pos hc hu).ne'
    have hsc := Real.sin_sq_add_cos_sq (θ t)
    refine ⟨mul_pos ha hu, ?_, ?_, ?_⟩
    · have h := ((hd.cos).const_sub 1).const_mul a
      convert h using 1
      field_simp
    · have h1 : HasDerivAt (fun t => a * Real.sin (θ t))
          (a * (Real.cos (θ t) * (c * (1 - Real.cos (θ t)))⁻¹)) t :=
        (hd.sin).const_mul a
      have h2 : HasDerivAt (fun t => c * (1 - Real.cos (θ t)))
          (c * (-(-Real.sin (θ t) * (c * (1 - Real.cos (θ t)))⁻¹))) t :=
        ((hd.cos).const_sub 1).const_mul c
      have h3 := h1.div h2 hcu
      convert h3 using 1
      have hu0 : (1 - Real.cos (θ t)) ≠ 0 := hu.ne'
      have hc0 : c ≠ 0 := hc.ne'
      have ha0 : a ≠ 0 := ha.ne'
      have hl0 : lam ≠ 0 := hlam.ne'
      field_simp
      linear_combination (-(1 - Real.cos (θ t))) * hc2 + a ^ 3 * hsc
    · have he' : e = lam / (2 * a) := by
        rw [hadef]; field_simp
      have hu0 : (1 - Real.cos (θ t)) ≠ 0 := hu.ne'
      have hc0 : c ≠ 0 := hc.ne'
      have ha0 : a ≠ 0 := ha.ne'
      have hl0 : lam ≠ 0 := hlam.ne'
      rw [he']
      field_simp
      linear_combination (-(Real.sin (θ t) ^ 2)) * hc2 + (c ^ 2 * lam) * hsc
  · have hcw : ContinuousWithinAt θ (Ici 0) 0 :=
      continuousWithinAt_right_of_monotoneOn_of_image_mem_nhdsWithin hθmono
        (Icc_mem_nhdsGE hTpos) (by rw [himg, hθ0]; exact Icc_mem_nhdsGE (by positivity))
    have h1 : Tendsto θ (𝓝[>] 0) (𝓝 0) := by
      have := (hcw.mono Ioi_subset_Ici_self).tendsto
      rwa [hθ0] at this
    have hg : Continuous (fun x : ℝ => a * (1 - Real.cos x)) := by fun_prop
    have := (hg.tendsto 0).comp h1
    simpa [Function.comp_def] using this
  · have hcw : ContinuousWithinAt θ (Iic T) T :=
      continuousWithinAt_left_of_monotoneOn_of_image_mem_nhdsWithin hθmono
        (Icc_mem_nhdsLE hTpos) (by rw [himg, hθT]; exact Icc_mem_nhdsLE (by positivity))
    have h1 : Tendsto θ (𝓝[<] T) (𝓝 (2 * Real.pi)) := by
      have := (hcw.mono Iio_subset_Iic_self).tendsto
      rwa [hθT] at this
    have hg : Continuous (fun x : ℝ => a * (1 - Real.cos x)) := by fun_prop
    have := (hg.tendsto (2 * Real.pi)).comp h1
    simpa [Function.comp_def] using this


/-! ### Bounds for the homothetic reference -/

theorem lip_of_hasDerivAt {f f' : ℝ → ℝ} {a b C : ℝ}
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hb : ∀ x ∈ Ioo a b, |f' x| ≤ C)
    {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (hst : s ≤ t) :
    |f t - f s| ≤ C * (t - s) := by
  have hsub : Icc s t ⊆ Ioo a b := fun x hx => ⟨lt_of_lt_of_le hs.1 hx.1, lt_of_le_of_lt hx.2 ht.2⟩
  have hint : interior (Icc s t) ⊆ Ioo a b := by
    rw [interior_Icc]; exact fun x hx => hsub ⟨hx.1.le, hx.2.le⟩
  have hcont : ContinuousOn f (Icc s t) := fun x hx => (hd x (hsub hx)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Icc s t)) :=
    fun x hx => (hd x (hint hx)).differentiableAt.differentiableWithinAt
  have hdn : DifferentiableOn ℝ (fun y => -f y) (interior (Icc s t)) := hdiff.neg
  have h1 := (convex_Icc s t).image_sub_le_mul_sub_of_deriv_le hcont hdiff (C := C)
    (fun x hx => by rw [(hd x (hint hx)).deriv]; exact (le_abs_self _).trans (hb x (hint hx)))
    s ⟨le_refl s, hst⟩ t ⟨hst, le_refl t⟩ hst
  have h2 := (convex_Icc s t).image_sub_le_mul_sub_of_deriv_le (f := fun y => -f y)
    (hcont.neg) hdn (C := C)
    (fun x hx => by
      rw [deriv.fun_neg, (hd x (hint hx)).deriv]
      exact (neg_le_abs _).trans (hb x (hint hx)))
    s ⟨le_refl s, hst⟩ t ⟨hst, le_refl t⟩ hst
  rw [abs_le]
  constructor <;> linarith

namespace IsHomRef

variable {lam e t₀ t₁ : ℝ} {R R' : ℝ → ℝ}

theorem R_le (h : IsHomRef lam e t₀ t₁ R R') (hlam : 0 < lam) (he : 0 < e) :
    ∀ t ∈ Ioo t₀ t₁, R t ≤ lam / e := by
  intro t ht
  obtain ⟨hpos, -, -, hen⟩ := h.2.1 t ht
  rw [le_div_iff₀ he]
  have : lam / R t = e + R' t ^ 2 / 2 := by linarith
  have h2 : lam = (e + R' t ^ 2 / 2) * R t := by
    rw [← this]; field_simp
  nlinarith [sq_nonneg (R' t), mul_nonneg (sq_nonneg (R' t)) hpos.le]

theorem speed_sq (h : IsHomRef lam e t₀ t₁ R R') (he : 0 < e) :
    ∀ t ∈ Ioo t₀ t₁, R' t ^ 2 * R t ≤ 2 * lam := by
  intro t ht
  obtain ⟨hpos, -, -, hen⟩ := h.2.1 t ht
  have h1 : R' t ^ 2 / 2 = lam / R t - e := by linarith
  have h2 : R' t ^ 2 = 2 * (lam / R t) - 2 * e := by linarith
  rw [h2]
  have : (2 * (lam / R t) - 2 * e) * R t = 2 * lam - 2 * e * R t := by
    field_simp
  rw [this]
  nlinarith [mul_pos he hpos]

/-- `d/dt R^(3/2)` is bounded by `(3/2) √(2λ)`. -/
theorem three_half_lip (h : IsHomRef lam e t₀ t₁ R R') (he : 0 < e)
    {s t : ℝ} (hs : s ∈ Ioo t₀ t₁) (ht : t ∈ Ioo t₀ t₁) (hst : s ≤ t) :
    |R t ^ ((3:ℝ) / 2) - R s ^ ((3:ℝ) / 2)| ≤ (3 / 2 * Real.sqrt (2 * lam)) * (t - s) := by
  refine lip_of_hasDerivAt (f := fun t => R t ^ ((3:ℝ) / 2))
    (f' := fun t => R' t * ((3:ℝ) / 2) * R t ^ ((3:ℝ) / 2 - 1)) (a := t₀) (b := t₁) ?_ ?_ hs ht hst
  · intro x hx
    obtain ⟨hpos, hR, -, -⟩ := h.2.1 x hx
    exact hR.rpow_const (Or.inl hpos.ne')
  · intro x hx
    obtain ⟨hpos, -, -, -⟩ := h.2.1 x hx
    have hsp := h.speed_sq he x hx
    have e1 : R x ^ ((3:ℝ) / 2 - 1) = Real.sqrt (R x) := by
      rw [show (3:ℝ) / 2 - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    rw [e1]
    have h1 : |R' x| * Real.sqrt (R x) ≤ Real.sqrt (2 * lam) := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _)]
      exact Real.sqrt_le_sqrt hsp
    have h2 : |R' x * ((3:ℝ) / 2) * Real.sqrt (R x)| = 3 / 2 * (|R' x| * Real.sqrt (R x)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      norm_num
      ring
    rw [h2]
    nlinarith

theorem endpoint_bound (h : IsHomRef lam e t₀ t₁ R R') (hlam : 0 < lam) (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioo t₀ t₁,
      R t ^ ((3:ℝ) / 2) ≤ C * (t - t₀) ∧ R t ^ ((3:ℝ) / 2) ≤ C * (t₁ - t) := by
  refine ⟨3 / 2 * Real.sqrt (2 * lam), by positivity, fun t ht => ?_⟩
  set C : ℝ := 3 / 2 * Real.sqrt (2 * lam) with hC
  have hφ : ∀ x : ℝ, Tendsto (fun r : ℝ => r ^ ((3:ℝ) / 2)) (𝓝 0) (𝓝 0) := fun x => by
    have := (Real.continuousAt_rpow_const 0 ((3:ℝ) / 2) (Or.inr (by norm_num))).tendsto
    simpa [Real.zero_rpow (by norm_num : ((3:ℝ) / 2) ≠ 0)] using this
  constructor
  · have hlim : Tendsto (fun s => R s ^ ((3:ℝ) / 2) + C * (t - s)) (𝓝[>] t₀)
        (𝓝 (0 + C * (t - t₀))) := by
      refine Tendsto.add ((hφ 0).comp h.2.2.1) ?_
      exact ((continuous_const.mul (continuous_const.sub continuous_id)).tendsto t₀).mono_left
        nhdsWithin_le_nhds
    have hev : ∀ᶠ s in 𝓝[>] t₀, R t ^ ((3:ℝ) / 2) ≤ R s ^ ((3:ℝ) / 2) + C * (t - s) := by
      filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
      have := h.three_half_lip he ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2.le
      rw [← hC] at this
      linarith [(abs_le.1 this).2]
    have := ge_of_tendsto hlim hev
    linarith
  · have hlim : Tendsto (fun s => R s ^ ((3:ℝ) / 2) + C * (s - t)) (𝓝[<] t₁)
        (𝓝 (0 + C * (t₁ - t))) := by
      refine Tendsto.add ((hφ 0).comp h.2.2.2) ?_
      exact ((continuous_const.mul (continuous_id.sub continuous_const)).tendsto t₁).mono_left
        nhdsWithin_le_nhds
    have hev : ∀ᶠ s in 𝓝[<] t₁, R t ^ ((3:ℝ) / 2) ≤ R s ^ ((3:ℝ) / 2) + C * (s - t) := by
      filter_upwards [Ioo_mem_nhdsLT ht.2] with s hs
      have := h.three_half_lip he ht ⟨ht.1.trans hs.1, hs.2⟩ hs.1.le
      rw [← hC] at this
      linarith [(abs_le.1 this).1]
    have := ge_of_tendsto hlim hev
    linarith

end IsHomRef


/-! ### The homothetic motion solves the relative field -/

/-- The homothetic state `(R xu, Ṙ xu, R xv, Ṙ xv)` as complex numbers. -/
def homState (xu xv Rv Rv' : ℝ) : HState :=
  (((Rv * xu : ℝ) : ℂ), ((Rv' * xu : ℝ) : ℂ), ((Rv * xv : ℝ) : ℂ), ((Rv' * xv : ℝ) : ℂ))

theorem accU_scale (m : Mass) {r : ℝ} (hr : 0 < r) (xu xv : ℝ) :
    accU m (r * xu) (r * xv) = accU m xu xv / r ^ 2 := by
  unfold accU
  rw [show r * xv - r * xu = r * (xv - xu) by ring, kr_mul hr, kr_mul hr, kr_mul hr]
  ring

theorem accV_scale (m : Mass) {r : ℝ} (hr : 0 < r) (xu xv : ℝ) :
    accV m (r * xu) (r * xv) = accV m xu xv / r ^ 2 := by
  unfold accV
  rw [show r * xu - r * xv = r * (xu - xv) by ring, kr_mul hr, kr_mul hr, kr_mul hr]
  ring

theorem homState_helioFree {xu xv : ℝ} (hu : xu ≠ 0) (hv : xv ≠ 0) (huv : xv ≠ xu) {Rv : ℝ}
    (hR : 0 < Rv) (Rv' : ℝ) : HelioFree (homState xu xv Rv Rv') := by
  refine ⟨?_, ?_, ?_⟩
  · simp [homState, hu, hR.ne']
  · simp [homState, hv, hR.ne']
  · intro h
    have h' := congrArg Complex.re h
    simp only [homState, Complex.ofReal_re] at h'
    exact huv (mul_left_cancel₀ hR.ne' h')

/-- **Deliverable 3.** The homothetic motion solves `relField` and is collision-free. -/
theorem homothetic_solves {m : Mass} {xu xv lam e t₀ t₁ : ℝ} {R R' : ℝ → ℝ}
    (hE : IsEulerCC m xu xv lam) (hR : IsHomRef lam e t₀ t₁ R R') :
    ∀ t ∈ Ioo t₀ t₁,
      HasDerivAt (fun t => homState xu xv (R t) (R' t))
        (relField m (homState xu xv (R t) (R' t))) t ∧
      HelioFree (homState xu xv (R t) (R' t)) := by
  intro t ht
  obtain ⟨hpos, hRd, hR'd, -⟩ := hR.2.1 t ht
  refine ⟨?_, homState_helioFree hE.1 hE.2.1 hE.2.2.1 hpos _⟩
  unfold homState
  rw [relField_real, accU_scale m hpos, accV_scale m hpos, hE.2.2.2.1, hE.2.2.2.2]
  have h1 := (hRd.mul_const xu).ofReal_comp
  have h2 := (hR'd.mul_const xu).ofReal_comp
  have h3 := (hRd.mul_const xv).ofReal_comp
  have h4 := (hR'd.mul_const xv).ofReal_comp
  have := h1.prodMk (h2.prodMk (h3.prodMk h4))
  convert this using 1
  simp only [Prod.mk.injEq, true_and]
  refine ⟨?_, ?_⟩ <;> (congr 1; ring)


/-! ### Derivative of the kernel in transverse directions -/

theorem euler_hasDerivAt_kern_line (w d : ℂ) (hw : w.im = 0) (hd : d.re = 0) (hw0 : w ≠ 0) :
    HasDerivAt (fun τ : ℝ => kern (w + τ • d)) ((‖w‖ ^ 3)⁻¹ • d) 0 := by
  have hwre : w.re ≠ 0 := fun h => hw0 (Complex.ext h hw)
  have hnorm : ∀ τ : ℝ, ‖w + τ • d‖ = Real.sqrt (w.re ^ 2 + τ ^ 2 * d.im ^ 2) := by
    intro τ
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp [hw, hd]
    ring
  have hfun : (fun τ : ℝ => kern (w + τ • d)) =
      fun τ : ℝ => ((Real.sqrt (w.re ^ 2 + τ ^ 2 * d.im ^ 2) ^ 3)⁻¹ : ℝ) • (w + τ • d) := by
    funext τ
    simp only [kern, hnorm]
  rw [hfun]
  have hpos : (w.re ^ 2 + (0:ℝ) ^ 2 * d.im ^ 2) ≠ 0 := by
    simp [hwre]
  have h1 : HasDerivAt (fun τ : ℝ => w.re ^ 2 + τ ^ 2 * d.im ^ 2)
      (0 * d.im ^ 2 * 2) 0 := by
    have := ((hasDerivAt_pow 2 (0:ℝ)).mul_const (d.im ^ 2)).const_add (w.re ^ 2)
    simpa using this
  have h2 := h1.sqrt hpos
  have h3 := (h2.pow 3)
  have hs : Real.sqrt (w.re ^ 2 + (0:ℝ) ^ 2 * d.im ^ 2) ≠ 0 := by
    rw [Ne, Real.sqrt_eq_zero']; push Not; positivity
  have h4 := h3.inv (pow_ne_zero 3 hs)
  have hl : HasDerivAt (fun τ : ℝ => w + τ • d) d 0 := by
    have := ((hasDerivAt_id (0:ℝ)).smul_const d).const_add w
    simpa using this
  have h5 := h4.smul hl
  convert h5 using 1
  have hn : Real.sqrt (w.re ^ 2) = ‖w‖ := by
    have := hnorm 0
    simpa using this.symm
  simp [hn]


/-! ### The Fréchet derivative of `relField` in imaginary directions -/

theorem euler_contDiffAt_relField (m : Mass) (s : HState) (h : HelioFree s) :
    ContDiffAt ℝ 1 (relField m) s := by
  have cu : ContDiff ℝ 1 (fun s : HState => s.1) := by fun_prop
  have cdu : ContDiff ℝ 1 (fun s : HState => s.2.1) := by fun_prop
  have cv : ContDiff ℝ 1 (fun s : HState => s.2.2.1) := by fun_prop
  have cdv : ContDiff ℝ 1 (fun s : HState => s.2.2.2) := by fun_prop
  have ku := contDiffAt_kern (cu.contDiffAt (x := s)) h.1
  have kv := contDiffAt_kern (cv.contDiffAt (x := s)) h.2.1
  have kvu := contDiffAt_kern ((cv.sub cu).contDiffAt (x := s)) (sub_ne_zero.2 h.2.2)
  have kuv := contDiffAt_kern ((cu.sub cv).contDiffAt (x := s)) (sub_ne_zero.2 (Ne.symm h.2.2))
  unfold relField
  refine ContDiffAt.prodMk cdu.contDiffAt (ContDiffAt.prodMk ?_ (ContDiffAt.prodMk
    cdv.contDiffAt ?_))
  · exact ((contDiffAt_const (c := -(m 0 + m 1))).smul ku).add
      ((contDiffAt_const (c := m 2)).smul (kvu.sub kv))
  · exact ((contDiffAt_const (c := -(m 1 + m 2))).smul kv).add
      ((contDiffAt_const (c := m 0)).smul (kuv.sub ku))

theorem euler_fderiv_eq_of_line {f : HState → HState} {s ξ v : HState} (hf : DifferentiableAt ℝ f s)
    (hl : HasDerivAt (fun τ : ℝ => f (s + τ • ξ)) v 0) : fderiv ℝ f s ξ = v := by
  have hline : HasDerivAt (fun τ : ℝ => s + τ • ξ) ξ 0 := by
    have := ((hasDerivAt_id (0:ℝ)).smul_const ξ).const_add s
    simpa using this
  have h2 := hf.hasFDerivAt.comp_hasDerivAt_of_eq (x := (0:ℝ)) hline (by simp)
  exact h2.unique hl

theorem relField_line_hasDerivAt (m : Mass) {X1 X2 : ℝ} (h1 : X1 ≠ 0) (h2 : X2 ≠ 0)
    (h12 : X2 ≠ X1) (d1 d2 p1 q1 p2 q2 : ℝ) :
    HasDerivAt (fun τ : ℝ => relField m (((X1 : ℂ), (d1 : ℂ), (X2 : ℂ), (d2 : ℂ)) +
        τ • (Complex.I * (p1 : ℂ), Complex.I * (q1 : ℂ), Complex.I * (p2 : ℂ),
          Complex.I * (q2 : ℂ))))
      (Complex.I * (q1 : ℂ),
        Complex.I * ((mxA m X1 X2 * p1 + mxB m X1 X2 * p2 : ℝ) : ℂ),
        Complex.I * (q2 : ℂ),
        Complex.I * ((mxC m X1 X2 * p1 + mxD m X1 X2 * p2 : ℝ) : ℂ)) 0 := by
  have hX12 : ((X2 : ℂ) - X1) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast h12)
  have hX21 : ((X1 : ℂ) - X2) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast h12.symm)
  have K1 := euler_hasDerivAt_kern_line (X1 : ℂ) (Complex.I * (p1 : ℂ)) (by simp) (by simp)
    (by exact_mod_cast h1)
  have K2 := euler_hasDerivAt_kern_line ((X2 : ℂ) - X1) (Complex.I * ((p2 - p1 : ℝ) : ℂ)) (by simp)
    (by simp) hX12
  have K3 := euler_hasDerivAt_kern_line (X2 : ℂ) (Complex.I * (p2 : ℂ)) (by simp) (by simp)
    (by exact_mod_cast h2)
  have K4 := euler_hasDerivAt_kern_line ((X1 : ℂ) - X2) (Complex.I * ((p1 - p2 : ℝ) : ℂ)) (by simp)
    (by simp) hX21
  have D1 : HasDerivAt (fun τ : ℝ => (d1 : ℂ) + τ • (Complex.I * (q1 : ℂ)))
      (Complex.I * (q1 : ℂ)) 0 := by
    have := ((hasDerivAt_id (0:ℝ)).smul_const (Complex.I * (q1 : ℂ))).const_add (d1 : ℂ)
    simpa using this
  have D2 : HasDerivAt (fun τ : ℝ => (d2 : ℂ) + τ • (Complex.I * (q2 : ℂ)))
      (Complex.I * (q2 : ℂ)) 0 := by
    have := ((hasDerivAt_id (0:ℝ)).smul_const (Complex.I * (q2 : ℂ))).const_add (d2 : ℂ)
    simpa using this
  have hfun : (fun τ : ℝ => relField m (((X1 : ℂ), (d1 : ℂ), (X2 : ℂ), (d2 : ℂ)) +
        τ • (Complex.I * (p1 : ℂ), Complex.I * (q1 : ℂ), Complex.I * (p2 : ℂ),
          Complex.I * (q2 : ℂ)))) =
      fun τ : ℝ => ((d1 : ℂ) + τ • (Complex.I * (q1 : ℂ)),
        (-(m 0 + m 1)) • kern ((X1 : ℂ) + τ • (Complex.I * (p1 : ℂ))) +
          (m 2) • (kern (((X2 : ℂ) - X1) + τ • (Complex.I * ((p2 - p1 : ℝ) : ℂ))) -
            kern ((X2 : ℂ) + τ • (Complex.I * (p2 : ℂ)))),
        (d2 : ℂ) + τ • (Complex.I * (q2 : ℂ)),
        (-(m 1 + m 2)) • kern ((X2 : ℂ) + τ • (Complex.I * (p2 : ℂ))) +
          (m 0) • (kern (((X1 : ℂ) - X2) + τ • (Complex.I * ((p1 - p2 : ℝ) : ℂ))) -
            kern ((X1 : ℂ) + τ • (Complex.I * (p1 : ℂ))))) := by
    funext τ
    simp only [relField, Prod.mk_add_mk, Prod.smul_mk]
    have e1 : (X2 : ℂ) + τ • (Complex.I * (p2 : ℂ)) - ((X1 : ℂ) + τ • (Complex.I * (p1 : ℂ))) =
        ((X2 : ℂ) - X1) + τ • (Complex.I * ((p2 - p1 : ℝ) : ℂ)) := by
      simp only [Complex.real_smul]; push_cast; ring
    have e2 : (X1 : ℂ) + τ • (Complex.I * (p1 : ℂ)) - ((X2 : ℂ) + τ • (Complex.I * (p2 : ℂ))) =
        ((X1 : ℂ) - X2) + τ • (Complex.I * ((p1 - p2 : ℝ) : ℂ)) := by
      simp only [Complex.real_smul]; push_cast; ring
    rw [e1, e2]
  rw [hfun]
  have key := D1.prodMk (((K1.const_smul (-(m 0 + m 1))).add
      ((K2.sub K3).const_smul (m 2))).prodMk (D2.prodMk
      ((K3.const_smul (-(m 1 + m 2))).add ((K4.sub K1).const_smul (m 0)))))
  convert key using 1
  have n1 : ‖(X1 : ℂ)‖ = |X1| := by simp
  have n2 : ‖(X2 : ℂ)‖ = |X2| := by simp
  have n21 : ‖(X2 : ℂ) - X1‖ = |X2 - X1| := by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have n12 : ‖(X1 : ℂ) - X2‖ = |X1 - X2| := by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  simp only [Prod.mk.injEq, true_and, n1, n2, n21, n12, Complex.real_smul, mxA, mxB, mxC, mxD]
  constructor <;> (push_cast; ring)

/-- The Fréchet derivative of `relField m` at a real collinear state applied to an imaginary
direction is given by the real matrix `Mx`. -/
theorem fderiv_relField_imag (m : Mass) {X1 X2 : ℝ} (h1 : X1 ≠ 0) (h2 : X2 ≠ 0)
    (h12 : X2 ≠ X1) (d1 d2 p1 q1 p2 q2 : ℝ) :
    fderiv ℝ (relField m) ((X1 : ℂ), (d1 : ℂ), (X2 : ℂ), (d2 : ℂ))
        (Complex.I * (p1 : ℂ), Complex.I * (q1 : ℂ), Complex.I * (p2 : ℂ), Complex.I * (q2 : ℂ)) =
      (Complex.I * (q1 : ℂ),
        Complex.I * ((mxA m X1 X2 * p1 + mxB m X1 X2 * p2 : ℝ) : ℂ),
        Complex.I * (q2 : ℂ),
        Complex.I * ((mxC m X1 X2 * p1 + mxD m X1 X2 * p2 : ℝ) : ℂ)) := by
  have hfree : HelioFree ((X1 : ℂ), (d1 : ℂ), (X2 : ℂ), (d2 : ℂ)) :=
    ⟨by simpa using h1, by simpa using h2, by simpa using h12⟩
  exact euler_fderiv_eq_of_line
    ((euler_contDiffAt_relField m _ hfree).differentiableAt one_ne_zero)
    (relField_line_hasDerivAt m h1 h2 h12 d1 d2 p1 q1 p2 q2)

theorem mxA_scale (m : Mass) {r : ℝ} (hr : 0 < r) (xu xv : ℝ) :
    mxA m (r * xu) (r * xv) = mxA m xu xv / r ^ 3 := by
  unfold mxA
  rw [show r * xv - r * xu = r * (xv - xu) by ring, abs_mul, abs_mul, abs_of_pos hr]
  ring

theorem mxB_scale (m : Mass) {r : ℝ} (hr : 0 < r) (xu xv : ℝ) :
    mxB m (r * xu) (r * xv) = mxB m xu xv / r ^ 3 := by
  unfold mxB
  rw [show r * xv - r * xu = r * (xv - xu) by ring, abs_mul, abs_mul, abs_of_pos hr]
  ring

theorem mxC_scale (m : Mass) {r : ℝ} (hr : 0 < r) (xu xv : ℝ) :
    mxC m (r * xu) (r * xv) = mxC m xu xv / r ^ 3 := by
  unfold mxC
  rw [show r * xu - r * xv = r * (xu - xv) by ring, abs_mul, abs_mul, abs_of_pos hr]
  ring

theorem mxD_scale (m : Mass) {r : ℝ} (hr : 0 < r) (xu xv : ℝ) :
    mxD m (r * xu) (r * xv) = mxD m xu xv / r ^ 3 := by
  unfold mxD
  rw [show r * xu - r * xv = r * (xu - xv) by ring, abs_mul, abs_mul, abs_of_pos hr]
  ring


/-! ### The transverse variation solves the linearized field -/

/-- The imaginary state `(i z nu, i ż nu, i z nv, i ż nv)`. -/
def imagState (nu nv zz zz' : ℝ) : HState :=
  (Complex.I * ((zz * nu : ℝ) : ℂ), Complex.I * ((zz' * nu : ℝ) : ℂ),
    Complex.I * ((zz * nv : ℝ) : ℂ), Complex.I * ((zz' * nv : ℝ) : ℂ))

/-- **Deliverable 4.** If `z̈ = -(κ/R³) z` then `ξ = (i z nu, i ż nu, i z nv, i ż nv)` solves the
linearized field along the homothetic reference, for any `n` with `Mx n = -κ n`. -/
theorem transverse_variation_of_eigen {m : Mass} {xu xv lam e t₀ t₁ kap nu nv : ℝ}
    {R R' z z' : ℝ → ℝ}
    (hE : IsEulerCC m xu xv lam) (hR : IsHomRef lam e t₀ t₁ R R')
    (hn1 : mxA m xu xv * nu + mxB m xu xv * nv = -kap * nu)
    (hn2 : mxC m xu xv * nu + mxD m xu xv * nv = -kap * nv)
    (hz : ∀ t ∈ Ioo t₀ t₁, HasDerivAt z (z' t) t ∧ HasDerivAt z' (-(kap / R t ^ 3) * z t) t) :
    ∀ t ∈ Ioo t₀ t₁,
      HasDerivAt (fun t => imagState nu nv (z t) (z' t))
        (fderiv ℝ (relField m) (homState xu xv (R t) (R' t)) (imagState nu nv (z t) (z' t))) t := by
  intro t ht
  obtain ⟨hpos, -, -, -⟩ := hR.2.1 t ht
  obtain ⟨hz1, hz2⟩ := hz t ht
  have hX1 : R t * xu ≠ 0 := mul_ne_zero hpos.ne' hE.1
  have hX2 : R t * xv ≠ 0 := mul_ne_zero hpos.ne' hE.2.1
  have hX12 : R t * xv ≠ R t * xu := fun h => hE.2.2.1 (mul_left_cancel₀ hpos.ne' h)
  have hf := fderiv_relField_imag m hX1 hX2 hX12 (R' t * xu) (R' t * xv) (z t * nu) (z' t * nu)
    (z t * nv) (z' t * nv)
  unfold homState imagState
  rw [hf, mxA_scale m hpos, mxB_scale m hpos, mxC_scale m hpos, mxD_scale m hpos]
  have h1 := (hz1.mul_const nu).ofReal_comp.const_mul Complex.I
  have h2 := (hz2.mul_const nu).ofReal_comp.const_mul Complex.I
  have h3 := (hz1.mul_const nv).ofReal_comp.const_mul Complex.I
  have h4 := (hz2.mul_const nv).ofReal_comp.const_mul Complex.I
  have key := h1.prodMk (h2.prodMk (h3.prodMk h4))
  convert key using 1
  have hR3 : R t ^ 3 ≠ 0 := pow_ne_zero 3 hpos.ne'
  have e1 : mxA m xu xv / R t ^ 3 * (z t * nu) + mxB m xu xv / R t ^ 3 * (z t * nv) =
      -(kap / R t ^ 3) * z t * nu := by
    field_simp
    linear_combination (z t) * hn1
  have e2 : mxC m xu xv / R t ^ 3 * (z t * nu) + mxD m xu xv / R t ^ 3 * (z t * nv) =
      -(kap / R t ^ 3) * z t * nv := by
    field_simp
    linear_combination (z t) * hn2
  rw [e1, e2]


/-! ### Energy of the homothetic reconstruction -/

theorem euler_virial {m : Mass} {xu xv lam : ℝ} (h : IsEulerCC m xu xv lam) :
    lam * massForm m xu xv xu xv =
      (m 0 + m 1 + m 2) * (m 0 * m 1 / |xu| + m 1 * m 2 / |xv| + m 0 * m 2 / |xu - xv|) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have iden : m 0 * m 1 * accU m xu xv * xu + m 1 * m 2 * accV m xu xv * xv +
      m 0 * m 2 * (accU m xu xv - accV m xu xv) * (xu - xv) =
      -((m 0 + m 1 + m 2) * (m 0 * m 1 * ((|xu| ^ 3)⁻¹ * xu ^ 2) +
        m 1 * m 2 * ((|xv| ^ 3)⁻¹ * xv ^ 2) + m 0 * m 2 * ((|xu - xv| ^ 3)⁻¹ * (xu - xv) ^ 2))) := by
    have habs : |xv - xu| = |xu - xv| := abs_sub_comm _ _
    unfold accU accV kr
    rw [habs]
    ring
  rw [h4, h5] at iden
  have e1 : (|xu| ^ 3)⁻¹ * xu ^ 2 = 1 / |xu| := by
    have : |xu| ≠ 0 := abs_ne_zero.2 h1
    rw [← sq_abs xu]; field_simp
  have e2 : (|xv| ^ 3)⁻¹ * xv ^ 2 = 1 / |xv| := by
    have : |xv| ≠ 0 := abs_ne_zero.2 h2
    rw [← sq_abs xv]; field_simp
  have e3 : (|xu - xv| ^ 3)⁻¹ * (xu - xv) ^ 2 = 1 / |xu - xv| := by
    have : |xu - xv| ≠ 0 := abs_ne_zero.2 (sub_ne_zero.2 (Ne.symm h3))
    rw [← sq_abs (xu - xv)]; field_simp
  rw [e1, e2, e3] at iden
  unfold massForm
  have : m 0 * m 1 / |xu| + m 1 * m 2 / |xv| + m 0 * m 2 / |xu - xv| =
      m 0 * m 1 * (1 / |xu|) + m 1 * m 2 * (1 / |xv|) + m 0 * m 2 * (1 / |xu - xv|) := by ring
  rw [this]
  linear_combination -iden

theorem recon_real_sub (m : Mass) (a b : ℝ) :
    eulerRecon m (a : ℂ) (b : ℂ) 1 - eulerRecon m (a : ℂ) (b : ℂ) 0 = ((-a : ℝ) : ℂ) ∧
    eulerRecon m (a : ℂ) (b : ℂ) 2 - eulerRecon m (a : ℂ) (b : ℂ) 0 = ((b - a : ℝ) : ℂ) ∧
    eulerRecon m (a : ℂ) (b : ℂ) 2 - eulerRecon m (a : ℂ) (b : ℂ) 1 = ((b : ℝ) : ℂ) := by
  refine ⟨?_, ?_, ?_⟩ <;> (simp [eulerRecon])

theorem recon_real_centre (m : Mass) (a b : ℝ) :
    centreOf m (a : ℂ) (b : ℂ) = ((-((m 0 + m 1 + m 2)⁻¹ * (m 0 * a + m 2 * b)) : ℝ) : ℂ) := by
  simp [centreOf, Complex.real_smul]
  ring

/-- Energy of the homothetic motion's centred reconstruction: `-(W/M) e` with `W/M` the centred
inertia of the unit configuration; in particular it is negative. -/
theorem homothetic_energy {m : Mass} (hm : PositiveMass m) {xu xv lam e t₀ t₁ : ℝ}
    {R R' : ℝ → ℝ} (hE : IsEulerCC m xu xv lam) (hR : IsHomRef lam e t₀ t₁ R R') {t : ℝ}
    (ht : t ∈ Ioo t₀ t₁) :
    energy m (eulerRecon m ((R t * xu : ℝ) : ℂ) ((R t * xv : ℝ) : ℂ))
        (eulerRecon m ((R' t * xu : ℝ) : ℂ) ((R' t * xv : ℝ) : ℂ)) =
      -(massForm m xu xv xu xv / (m 0 + m 1 + m 2)) * e := by
  obtain ⟨hpos, -, -, hen⟩ := hR.2.1 t ht
  have hM : (m 0 + m 1 + m 2) ≠ 0 := by have := hm 0; have := hm 1; have := hm 2; positivity
  have hvir := euler_virial hE
  obtain ⟨s1, s2, s3⟩ := recon_real_sub m (R t * xu) (R t * xv)
  have hu := hE.1
  have hv := hE.2.1
  have huv : xu - xv ≠ 0 := sub_ne_zero.2 (Ne.symm hE.2.2.1)
  have hRr : R t ≠ 0 := hpos.ne'
  have n1 : ‖eulerRecon m ((R t * xu : ℝ) : ℂ) ((R t * xv : ℝ) : ℂ) 1 -
      eulerRecon m ((R t * xu : ℝ) : ℂ) ((R t * xv : ℝ) : ℂ) 0‖ = R t * |xu| := by
    rw [s1, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos hpos]
  have n2 : ‖eulerRecon m ((R t * xu : ℝ) : ℂ) ((R t * xv : ℝ) : ℂ) 2 -
      eulerRecon m ((R t * xu : ℝ) : ℂ) ((R t * xv : ℝ) : ℂ) 0‖ = R t * |xu - xv| := by
    rw [s2, Complex.norm_real, Real.norm_eq_abs, show R t * xv - R t * xu = -(R t * (xu - xv))
      by ring, abs_neg, abs_mul, abs_of_pos hpos]
  have n3 : ‖eulerRecon m ((R t * xu : ℝ) : ℂ) ((R t * xv : ℝ) : ℂ) 2 -
      eulerRecon m ((R t * xu : ℝ) : ℂ) ((R t * xv : ℝ) : ℂ) 1‖ = R t * |xv| := by
    rw [s3, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hpos]
  unfold energy
  simp only [Fin.sum_univ_three]
  have d01 : (0 : Fin 3) < 1 := by decide
  have d02 : (0 : Fin 3) < 2 := by decide
  have d12 : (1 : Fin 3) < 2 := by decide
  have d10 : ¬ (1 : Fin 3) < 0 := by decide
  have d20 : ¬ (2 : Fin 3) < 0 := by decide
  have d21 : ¬ (2 : Fin 3) < 1 := by decide
  simp only [d01, d02, d12, d10, d20, d21, lt_self_iff_false, ite_true, ite_false]
  rw [n1, n2, n3]
  have hc := recon_real_centre m (R' t * xu) (R' t * xv)
  have r0 : eulerRecon m ((R' t * xu : ℝ) : ℂ) ((R' t * xv : ℝ) : ℂ) 0 =
      ((-((m 0 + m 1 + m 2)⁻¹ * (m 0 * (R' t * xu) + m 2 * (R' t * xv))) + R' t * xu : ℝ) : ℂ) := by
    simp only [eulerRecon, Matrix.cons_val_zero, hc]; push_cast; ring
  have r1 : eulerRecon m ((R' t * xu : ℝ) : ℂ) ((R' t * xv : ℝ) : ℂ) 1 =
      ((-((m 0 + m 1 + m 2)⁻¹ * (m 0 * (R' t * xu) + m 2 * (R' t * xv))) : ℝ) : ℂ) := by
    simp only [eulerRecon, Matrix.cons_val_one, Matrix.cons_val_zero, hc]
  have r2 : eulerRecon m ((R' t * xu : ℝ) : ℂ) ((R' t * xv : ℝ) : ℂ) 2 =
      ((-((m 0 + m 1 + m 2)⁻¹ * (m 0 * (R' t * xu) + m 2 * (R' t * xv))) + R' t * xv : ℝ) : ℂ) := by
    simp only [eulerRecon, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hc]
    push_cast; ring
  rw [r0, r1, r2, Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, sq_abs]
  have hu' : |xu| ≠ 0 := abs_ne_zero.2 hu
  have hv' : |xv| ≠ 0 := abs_ne_zero.2 hv
  have huv' : |xu - xv| ≠ 0 := abs_ne_zero.2 huv
  have hU : m 0 * m 1 / |xu| + m 1 * m 2 / |xv| + m 0 * m 2 / |xu - xv| =
      lam * massForm m xu xv xu xv / (m 0 + m 1 + m 2) := by
    rw [hvir]; field_simp
  have hpot : m 0 * m 1 / (R t * |xu|) + m 0 * m 2 / (R t * |xu - xv|) +
      m 1 * m 2 / (R t * |xv|) = (lam * massForm m xu xv xu xv / (m 0 + m 1 + m 2)) / R t := by
    rw [← hU]; field_simp; ring
  have he' : e = lam / R t - R' t ^ 2 / 2 := by linarith
  have hK : (m 0 * (-((m 0 + m 1 + m 2)⁻¹ * (m 0 * (R' t * xu) + m 2 * (R' t * xv))) +
        R' t * xu) ^ 2 +
      m 1 * (-((m 0 + m 1 + m 2)⁻¹ * (m 0 * (R' t * xu) + m 2 * (R' t * xv)))) ^ 2 +
      m 2 * (-((m 0 + m 1 + m 2)⁻¹ * (m 0 * (R' t * xu) + m 2 * (R' t * xv))) +
        R' t * xv) ^ 2) = R' t ^ 2 * massForm m xu xv xu xv / (m 0 + m 1 + m 2) := by
    unfold massForm
    field_simp
    ring
  have key : (m 0 * (-((m 0 + m 1 + m 2)⁻¹ * (m 0 * (R' t * xu) + m 2 * (R' t * xv))) +
        R' t * xu) ^ 2 +
      m 1 * (-((m 0 + m 1 + m 2)⁻¹ * (m 0 * (R' t * xu) + m 2 * (R' t * xv)))) ^ 2 +
      m 2 * (-((m 0 + m 1 + m 2)⁻¹ * (m 0 * (R' t * xu) + m 2 * (R' t * xv))) +
        R' t * xv) ^ 2) / 2 -
      (m 0 * m 1 / (R t * |xu|) + m 0 * m 2 / (R t * |xu - xv|) + m 1 * m 2 / (R t * |xv|)) =
      -(massForm m xu xv xu xv / (m 0 + m 1 + m 2)) * e := by
    rw [hK, hpot, he']
    field_simp
    ring
  linarith [key]


theorem massForm_self_pos {m : Mass} (hm : PositiveMass m) {xu xv : ℝ} (hu : xu ≠ 0) :
    0 < massForm m xu xv xu xv := by
  have h0 := hm 0
  have h1 := hm 1
  have h2 := hm 2
  unfold massForm
  have : 0 < xu ^ 2 := by positivity
  nlinarith [mul_pos (mul_pos h0 h1) this, mul_nonneg (mul_pos h1 h2).le (sq_nonneg xv),
    mul_nonneg (mul_pos h0 h2).le (sq_nonneg (xu - xv))]

/-- The reconstructed three-body energy of the homothetic motion is `-(W/M) e < 0`. -/
theorem homothetic_energy_neg {m : Mass} (hm : PositiveMass m) {xu xv lam e t₀ t₁ : ℝ}
    {R R' : ℝ → ℝ} (hE : IsEulerCC m xu xv lam) (hR : IsHomRef lam e t₀ t₁ R R') (he : 0 < e)
    {t : ℝ} (ht : t ∈ Ioo t₀ t₁) :
    energy m (eulerRecon m ((R t * xu : ℝ) : ℂ) ((R t * xv : ℝ) : ℂ))
        (eulerRecon m ((R' t * xu : ℝ) : ℂ) ((R' t * xv : ℝ) : ℂ)) < 0 := by
  rw [homothetic_energy hm hE hR ht]
  have hM : 0 < m 0 + m 1 + m 2 := by have := hm 0; have := hm 1; have := hm 2; positivity
  have hW := massForm_self_pos hm (xv := xv) hE.1
  have : 0 < massForm m xu xv xu xv / (m 0 + m 1 + m 2) * e := by positivity
  linarith

/-- **Deliverable 4 (Euler form).** At an Euler configuration with `κ = T - λ`, if
`z̈ = -(κ/R³) z`, then `ξ = (i z nu, i ż nu, i z nv, i ż nv)` with the explicit eigenvector
`n = (eulerNu, eulerNv)` satisfies `ξ' = D(relField m)(γ) ξ`. -/
theorem transverse_variation {m : Mass} {xu xv lam e t₀ t₁ : ℝ} {R R' z z' : ℝ → ℝ}
    (hE : IsEulerCC m xu xv lam) (hR : IsHomRef lam e t₀ t₁ R R')
    (hz : ∀ t ∈ Ioo t₀ t₁, HasDerivAt z (z' t) t ∧
      HasDerivAt z' (-(kappa m xu xv lam / R t ^ 3) * z t) t) :
    ∀ t ∈ Ioo t₀ t₁,
      HasDerivAt (fun t => imagState (eulerNu m xu xv) (eulerNv m xu xv) (z t) (z' t))
        (fderiv ℝ (relField m) (homState xu xv (R t) (R' t))
          (imagState (eulerNu m xu xv) (eulerNv m xu xv) (z t) (z' t))) t :=
  transverse_variation_of_eigen hE hR (euler_eigen hE).1 (euler_eigen hE).2 hz

end ACS4
