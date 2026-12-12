import ACS4.BMarkData

noncomputable section
namespace ACS4

/-! ## `bmdu`, `bmdY` depend on `o.v t₀` linearly -/

theorem bmdu_eq {m : Mass} (o : Orbit m) (t₀ x y : ℝ) :
    bmdu o t₀ x y = (bmLam x y / bmKapLam x y : ℝ) • (o.v t₀ 0 - o.v t₀ 1) := by
  unfold bmdu
  rw [bmv_zero]
  simp [smul_sub]

theorem bmdY_eq {m : Mass} (o : Orbit m) (t₀ x y : ℝ) :
    bmdY o t₀ x y = (bmLam x y / bmKapLam x y : ℝ) •
      ((o.v t₀ 2 - o.v t₀ 1) - (bmAlpha m : ℂ) * (o.v t₀ 0 - o.v t₀ 1)) := by
  unfold bmdY
  rw [bmdu_eq, bmv_zero]
  simp only [Pi.smul_apply, Complex.real_smul]
  push_cast
  ring

/-! ## Conjugation -/

theorem conj_q_apply {m : Mass} (o : Orbit m) (t : ℝ) (i : Body) :
    o.conj.q t i = star (o.q t i) := rfl

theorem conj_v_apply {m : Mass} (o : Orbit m) (t : ℝ) (i : Body) :
    o.conj.v t i = star (o.v t i) := rfl

theorem bmdu_conj {m : Mass} (o : Orbit m) (t₀ x y : ℝ) :
    bmdu o.conj t₀ x y = star (bmdu o t₀ x y) := by
  rw [bmdu_eq, bmdu_eq, conj_v_apply, conj_v_apply, Complex.real_smul, Complex.real_smul]
  simp [Complex.conj_ofReal]

theorem bmdY_conj {m : Mass} (o : Orbit m) (t₀ x y : ℝ) :
    bmdY o.conj t₀ x y = star (bmdY o t₀ x y) := by
  rw [bmdY_eq, bmdY_eq, conj_v_apply, conj_v_apply, conj_v_apply, Complex.real_smul,
    Complex.real_smul]
  simp [Complex.conj_ofReal]

theorem bmA_conj {m : Mass} (o : Orbit m) (t₀ x y : ℝ) :
    bmA o.conj t₀ x y = bmA o t₀ x y := by
  unfold bmA; rw [bmdu_conj]; simp

theorem bmP_conj {m : Mass} (o : Orbit m) (t₀ x y : ℝ) :
    bmP o.conj t₀ x y = -bmP o t₀ x y := by
  unfold bmP; rw [bmdu_conj]; simp

theorem bmB_conj {m : Mass} (o : Orbit m) (t₀ x y : ℝ) :
    bmB o.conj t₀ x y = bmB o t₀ x y := by
  unfold bmB; rw [bmdY_conj]; simp

theorem conj_q_diff0 {m : Mass} (o : Orbit m) (t₀ : ℝ) :
    o.conj.q t₀ 0 - o.conj.q t₀ 1 = star (o.q t₀ 0 - o.q t₀ 1) := by
  simp [conj_q_apply]

theorem conj_q_diff2 {m : Mass} (o : Orbit m) (t₀ : ℝ) :
    o.conj.q t₀ 2 - o.conj.q t₀ 1 = star (o.q t₀ 2 - o.q t₀ 1) := by
  simp [conj_q_apply]

theorem conj_normal_form0 {m : Mass} (o : Orbit m) {t₀ x : ℝ}
    (h : o.q t₀ 0 - o.q t₀ 1 = -(x : ℂ)) :
    o.conj.q t₀ 0 - o.conj.q t₀ 1 = -(x : ℂ) := by
  rw [conj_q_diff0, h]; simp [Complex.conj_ofReal]

theorem conj_normal_form2 {m : Mass} (o : Orbit m) {t₀ y : ℝ}
    (h : o.q t₀ 2 - o.q t₀ 1 = (y : ℂ)) :
    o.conj.q t₀ 2 - o.conj.q t₀ 1 = (y : ℂ) := by
  rw [conj_q_diff2, h]; simp [Complex.conj_ofReal]

/-! ## Reversal -/

theorem reverse_domain_iff {m : Mass} (o : Orbit m) (t₀ : ℝ) :
    -t₀ ∈ o.reverse.domain ↔ t₀ ∈ o.domain := by
  show -(-t₀) ∈ o.domain ↔ t₀ ∈ o.domain
  rw [neg_neg]

theorem reverse_q_neg {m : Mass} (o : Orbit m) (t₀ : ℝ) :
    o.reverse.q (-t₀) = o.q t₀ := by
  show o.q (-(-t₀)) = o.q t₀
  rw [neg_neg]

theorem reverse_v_neg {m : Mass} (o : Orbit m) (t₀ : ℝ) :
    o.reverse.v (-t₀) = fun i => -o.v t₀ i := by
  funext i
  show -o.v (-(-t₀)) i = -o.v t₀ i
  rw [neg_neg]

theorem bmdu_reverse {m : Mass} (o : Orbit m) (t₀ x y : ℝ) :
    bmdu o.reverse (-t₀) x y = -bmdu o t₀ x y := by
  rw [bmdu_eq, bmdu_eq, reverse_v_neg]
  simp [Complex.real_smul]
  ring

theorem bmdY_reverse {m : Mass} (o : Orbit m) (t₀ x y : ℝ) :
    bmdY o.reverse (-t₀) x y = -bmdY o t₀ x y := by
  rw [bmdY_eq, bmdY_eq, reverse_v_neg]
  simp [Complex.real_smul]
  ring

theorem bmA_reverse {m : Mass} (o : Orbit m) (t₀ x y : ℝ) :
    bmA o.reverse (-t₀) x y = -bmA o t₀ x y := by
  unfold bmA; rw [bmdu_reverse]; simp

theorem bmP_reverse {m : Mass} (o : Orbit m) (t₀ x y : ℝ) :
    bmP o.reverse (-t₀) x y = -bmP o t₀ x y := by
  unfold bmP; rw [bmdu_reverse]; simp

theorem bmB_reverse {m : Mass} (o : Orbit m) (t₀ x y : ℝ) :
    bmB o.reverse (-t₀) x y = -bmB o t₀ x y := by
  unfold bmB; rw [bmdY_reverse]; simp

theorem reverse_normal_form0 {m : Mass} (o : Orbit m) {t₀ x : ℝ}
    (h : o.q t₀ 0 - o.q t₀ 1 = -(x : ℂ)) :
    o.reverse.q (-t₀) 0 - o.reverse.q (-t₀) 1 = -(x : ℂ) := by
  rw [reverse_q_neg]; exact h

theorem reverse_normal_form2 {m : Mass} (o : Orbit m) {t₀ y : ℝ}
    (h : o.q t₀ 2 - o.q t₀ 1 = (y : ℂ)) :
    o.reverse.q (-t₀) 2 - o.reverse.q (-t₀) 1 = (y : ℂ) := by
  rw [reverse_q_neg]; exact h

/-! ## Reversal composed with conjugation -/

theorem reverse_conj_domain_iff {m : Mass} (o : Orbit m) (t₀ : ℝ) :
    -t₀ ∈ o.reverse.conj.domain ↔ t₀ ∈ o.domain :=
  reverse_domain_iff o t₀

theorem bmA_reverse_conj {m : Mass} (o : Orbit m) (t₀ x y : ℝ) :
    bmA o.reverse.conj (-t₀) x y = -bmA o t₀ x y := by
  rw [bmA_conj, bmA_reverse]

theorem bmP_reverse_conj {m : Mass} (o : Orbit m) (t₀ x y : ℝ) :
    bmP o.reverse.conj (-t₀) x y = bmP o t₀ x y := by
  rw [bmP_conj, bmP_reverse, neg_neg]

theorem bmB_reverse_conj {m : Mass} (o : Orbit m) (t₀ x y : ℝ) :
    bmB o.reverse.conj (-t₀) x y = -bmB o t₀ x y := by
  rw [bmB_conj, bmB_reverse]

theorem reverse_conj_normal_form0 {m : Mass} (o : Orbit m) {t₀ x : ℝ}
    (h : o.q t₀ 0 - o.q t₀ 1 = -(x : ℂ)) :
    o.reverse.conj.q (-t₀) 0 - o.reverse.conj.q (-t₀) 1 = -(x : ℂ) :=
  conj_normal_form0 _ (reverse_normal_form0 o h)

theorem reverse_conj_normal_form2 {m : Mass} (o : Orbit m) {t₀ y : ℝ}
    (h : o.q t₀ 2 - o.q t₀ 1 = (y : ℂ)) :
    o.reverse.conj.q (-t₀) 2 - o.reverse.conj.q (-t₀) 1 = (y : ℂ) :=
  conj_normal_form2 _ (reverse_normal_form2 o h)

end ACS4
