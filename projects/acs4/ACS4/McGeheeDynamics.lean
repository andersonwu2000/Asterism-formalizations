import ACS4.McGeheeStrip
import ACS4.ConeContinuation

/-!
# The McGehee strip: dynamics (energy bootstrap, cone persistence, first exit)

Along a solution of `helioField a c ε` with zero angular momentum balance, which stays in the
geometric strip `Geo` (no upper bound on `ν`), we prove:

* the Kepler energies control `ν`, `A`, `C` (`energy_controls`, `energy_bound`);
* a bootstrap/persistence theorem: the cone `J ≥ kδ` is invariant, `δ` increases, `r` decreases,
  the energies `|r e_i|` stay `≤ E_b` and `ν_i ≤ B(E_b)` (`persistence`);
* the first-exit theorem before the next syzygy (`first_exit`).
-/

noncomputable section

open Filter Topology Set

namespace ACS4

/-! ### The geometric strip -/

/-- The geometric strip: the `Strip` conditions without the upper bounds on `ν`. -/
def Geo (s : HState) : Prop :=
  s.1 ≠ 0 ∧ s.2.2.1 ≠ 0 ∧ 1 / 2 ≤ ‖s.1‖ / ‖s.2.2.1‖ ∧ ‖s.1‖ / ‖s.2.2.1‖ ≤ 2 ∧
    0 ≤ antiAngle s ∧ antiAngle s ≤ 1 / 10 ∧ 1 / 2 ≤ nu1 s ∧ 1 / 2 ≤ nu2 s

theorem strip_of_geo {νmax : ℝ} {s : HState} (h : Geo s) (h1 : nu1 s ≤ νmax)
    (h2 : nu2 s ≤ νmax) : Strip νmax s :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h1,
    h.2.2.2.2.2.2.2, h2⟩

theorem Strip.geo {νmax : ℝ} {s : HState} (h : Strip νmax s) : Geo s :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1⟩

theorem strip_of_geo' {s : HState} (h : Geo s) : Strip (max (nu1 s) (nu2 s)) s :=
  strip_of_geo h (le_max_left _ _) (le_max_right _ _)

theorem Geo.rr_pos {s : HState} (h : Geo s) : 0 < rr s := (strip_norms (strip_of_geo' h)).2.2.1

theorem Geo.helioFree {s : HState} (h : Geo s) : s.2.2.1 ≠ s.1 := by
  intro he
  have h1 := (strip_norm_sub (strip_of_geo' h)).1
  have p := (strip_norms (strip_of_geo' h)).2.1
  rw [he, sub_self, norm_zero] at h1
  rw [he] at p
  linarith

/-! ### 1. Energy controls `ν`, `A`, `C` -/

theorem norm_sq_split (z w : ℂ) (hz : z ≠ 0) :
    ‖w‖ ^ 2 = ((star z * w).re / ‖z‖) ^ 2 + (star z * w).im ^ 2 / ‖z‖ ^ 2 := by
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hsq : (‖z‖ * ‖w‖) ^ 2 = (star z * w).re ^ 2 + (star z * w).im ^ 2 := by
    have := Complex.sq_norm (star z * w)
    rw [Complex.normSq_apply, norm_mul, norm_star, mul_pow] at this
    rw [mul_pow, this]; ring
  field_simp
  linarith

/-- One-body version: `2 r e = ν² + q² A² - 2 (1 + ε a) q` with `q = r / ‖u‖`. -/
theorem energy_identity {z w : ℂ} {r nu A m : ℝ} (hz : z ≠ 0) (hr : 0 < r)
    (hrad : (star z * w).re / ‖z‖ = -nu / Real.sqrt r)
    (him : (star z * w).im = -Real.sqrt r * A) :
    2 * r * (‖w‖ ^ 2 / 2 - m / ‖z‖) =
      nu ^ 2 + (r / ‖z‖) ^ 2 * A ^ 2 - 2 * m * (r / ‖z‖) := by
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hρ : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
  have hs : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
  rw [norm_sq_split z w hz, hrad, him]
  field_simp
  have h4 : Real.sqrt r ^ 4 = r ^ 2 := by rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, hs]
  rw [h4, hs]

/-- Elementary consequences on the strip for one body. -/
theorem energy_one {r nu A x m e : ℝ} (hr : 0 < r) (hx1 : 2 / 3 * r ≤ x) (hx2 : x ≤ 4 / 3 * r)
    (hm : 0 ≤ m) (hid : 2 * r * e = nu ^ 2 + (r / x) ^ 2 * A ^ 2 - 2 * m * (r / x)) :
    nu ^ 2 ≤ 2 * r * e + 3 * m ∧ A ^ 2 ≤ 16 / 9 * (2 * r * e + 3 * m) := by
  have hx : 0 < x := by linarith
  have hq1 : r / x ≤ 3 / 2 := by rw [div_le_iff₀ hx]; linarith
  have hq2 : 3 / 4 ≤ r / x := by rw [le_div_iff₀ hx]; linarith
  set q := r / x
  have hq0 : 0 ≤ q := by linarith
  have h1 : 0 ≤ q ^ 2 * A ^ 2 := by positivity
  have hq2' : 9 / 16 ≤ q ^ 2 := by nlinarith
  have h2 : 9 / 16 * A ^ 2 ≤ q ^ 2 * A ^ 2 := mul_le_mul_of_nonneg_right hq2' (sq_nonneg A)
  have h3 : m * q ≤ m * (3 / 2) := mul_le_mul_of_nonneg_left hq1 hm
  have h4 := sq_nonneg nu
  constructor
  · nlinarith
  · nlinarith

/-- Goal 1.  In the geometric strip the Kepler energies bound `ν_i`, `A`, `C`:
`ν₁² ≤ 2 r e₁ + 3 (1 + ε a)`, `A² ≤ 16/9 (2 r e₁ + 3 (1 + ε a))`, and likewise for body 2
with `c`, `C`. -/
theorem energy_controls {a c ε : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hε : 0 ≤ ε) {s : HState}
    (h : Geo s) :
    (nu1 s ^ 2 ≤ 2 * rr s * eKep1 a ε s + 3 * (1 + ε * a) ∧
      Aq s ^ 2 ≤ 16 / 9 * (2 * rr s * eKep1 a ε s + 3 * (1 + ε * a))) ∧
    (nu2 s ^ 2 ≤ 2 * rr s * eKep2 c ε s + 3 * (1 + ε * c) ∧
      Cq s ^ 2 ≤ 16 / 9 * (2 * rr s * eKep2 c ε s + 3 * (1 + ε * c))) := by
  have hS := strip_of_geo' h
  obtain ⟨p1, p2, hr, l1, u1, l2, u2⟩ := strip_norms hS
  obtain ⟨e1, e2, e3, e4, -, hρ⟩ := ell_rad_eq hr
  have hm1 : 0 ≤ 1 + ε * a := by positivity
  have hm2 : 0 ≤ 1 + ε * c := by positivity
  constructor
  · refine energy_one hr l1 u1 hm1 ?_
    exact energy_identity (z := s.1) (w := s.2.1) (nu := nu1 s) (A := Aq s) h.1 hr
      (by rw [← e3]; rfl) (by rw [← e1]; rfl)
  · refine energy_one hr l2 u2 hm2 ?_
    have := energy_identity (z := s.2.2.1) (w := s.2.2.2) (r := rr s) (nu := nu2 s) (A := -Cq s)
      (m := 1 + ε * c) h.2.1 hr
      (by rw [← e4]; rfl) (by rw [show (star s.2.2.1 * s.2.2.2).im = ell2 s from rfl, e2]; ring)
    rw [neg_sq] at this
    exact this

/-- The explicit bound `B(E)`. -/
def Bbd (a c E : ℝ) : ℝ := 4 * E + 6 * (1 + a + c)

theorem abs_le_of_sq_le {x Y B : ℝ} (hY : x ^ 2 ≤ Y) (hB : (1 + Y) / 2 ≤ B) :
    |x| ≤ B := by
  have h1 : |x| ≤ (1 + x ^ 2) / 2 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  linarith

/-- Goal 1, bounded form: `|r e_i| ≤ E` gives `ν_i, |A|, |C| ≤ B(E)`. -/
theorem energy_bound {a c ε E : ℝ} (ha : 0 < a) (hc : 0 < c) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hE : 0 ≤ E) {s : HState} (h : Geo s) (h1 : |rr s * eKep1 a ε s| ≤ E)
    (h2 : |rr s * eKep2 c ε s| ≤ E) :
    nu1 s ≤ Bbd a c E ∧ nu2 s ≤ Bbd a c E ∧ |Aq s| ≤ Bbd a c E ∧ |Cq s| ≤ Bbd a c E := by
  obtain ⟨⟨n1, A1⟩, n2, C1⟩ := energy_controls ha.le hc.le hε h
  have i1 := (abs_le.1 h1).2
  have i2 := (abs_le.1 h2).2
  have hεa : ε * a ≤ a := by nlinarith
  have hεc : ε * c ≤ c := by nlinarith
  set X := 2 * E + 3 * (1 + a + c) with hX
  have hX3 : 3 ≤ X := by rw [hX]; linarith
  have hB : Bbd a c E = 2 * X := by unfold Bbd; rw [hX]; ring
  rw [hB]
  have b1 : nu1 s ^ 2 ≤ X := by rw [hX]; nlinarith
  have b2 : nu2 s ^ 2 ≤ X := by rw [hX]; nlinarith
  have b3 : Aq s ^ 2 ≤ 16 / 9 * X := by rw [hX]; nlinarith
  have b4 : Cq s ^ 2 ≤ 16 / 9 * X := by rw [hX]; nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (le_abs_self _).trans (abs_le_of_sq_le b1 (by linarith))
  · exact (le_abs_self _).trans (abs_le_of_sq_le b2 (by linarith))
  · exact abs_le_of_sq_le b3 (by linarith)
  · exact abs_le_of_sq_le b4 (by linarith)

/-! ### Abstract real-analysis lemmas -/

theorem extend_of_eventually {P : ℝ → Prop} {t T : ℝ} (hT : t < T)
    (h : ∀ᶠ s in 𝓝[>] t, P s) : ∃ δ > 0, t + δ ≤ T ∧ ∀ s ∈ Ioo t (t + δ), P s := by
  have h2 := h.and (Ioo_mem_nhdsGT hT)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h2
  refine ⟨min u T - t, sub_pos.2 (lt_min hu hT), by linarith [min_le_right u T], ?_⟩
  intro s hs
  have hs' : s ∈ Ioo t u := ⟨hs.1, by linarith [hs.2, min_le_left u T]⟩
  exact (hsub hs').1

theorem nonneg_of_left {φ : ℝ → ℝ} {t₀ t : ℝ} (hφ : ContinuousAt φ t) (ht : t₀ < t)
    (h : ∀ s ∈ Ioo t₀ t, 0 ≤ φ s) : 0 ≤ φ t := by
  have ht' : Tendsto φ (𝓝[<] t) (𝓝 (φ t)) := hφ.tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto ht' ?_
  filter_upwards [Ioo_mem_nhdsLT ht] with s hs using h s hs

/-- Barrier argument: `f ≥ k g` and `g ≥ g t₀` persist, when `g` increases inside the cone and
`f - k g` is increasing at its zeros. -/
theorem abstract_cone {f g : ℝ → ℝ} {k t₀ T : ℝ}
    (hf : ∀ t ∈ Icc t₀ T, ContinuousAt f t) (hg : ∀ t ∈ Icc t₀ T, ContinuousAt g t)
    (hrate : ∀ t ∈ Icc t₀ T, 0 < g t → k * g t ≤ f t → ∃ d, 0 < d ∧ HasDerivAt g d t)
    (hbar : ∀ t ∈ Icc t₀ T, 0 < g t → f t = k * g t →
      ∃ w, 0 < w ∧ HasDerivAt (fun s => f s - k * g s) w t)
    (h0 : 0 < g t₀) (hJ0 : k * g t₀ ≤ f t₀) :
    ∀ t ∈ Icc t₀ T, g t₀ ≤ g t ∧ k * g t ≤ f t := by
  have key := real_induction_Ioc (fun s => g t₀ ≤ g s ∧ k * g s ≤ f s) (a := t₀) (b := T) ?_ ?_
  · intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h; exact ⟨le_rfl, hJ0⟩
    · exact key t ⟨h, ht.2⟩
  · intro t ht hP
    have hI : t ∈ Icc t₀ T := ⟨ht.1.le, ht.2⟩
    constructor
    · exact sub_nonneg.1 (nonneg_of_left (φ := fun s => g s - g t₀)
        ((hg t hI).sub continuousAt_const) ht.1 (fun s hs => sub_nonneg.2 (hP s hs).1))
    · exact sub_nonneg.1 (nonneg_of_left (φ := fun s => f s - k * g s)
        ((hf t hI).sub ((hg t hI).const_mul k)) ht.1 (fun s hs => sub_nonneg.2 (hP s hs).2))
  · intro t ht htT hP
    have hPt : g t₀ ≤ g t ∧ k * g t ≤ f t := by
      rcases eq_or_lt_of_le ht.1 with h | h
      · subst h; exact ⟨le_rfl, hJ0⟩
      · exact hP t ⟨h, le_rfl⟩
    have hpos : 0 < g t := lt_of_lt_of_le h0 hPt.1
    obtain ⟨d, hd, hgd⟩ := hrate t ht hpos hPt.2
    have e1 : ∀ᶠ s in 𝓝[>] t, g t < g s := eventually_gt_of_deriv_pos hgd hd
    have e2 : ∀ᶠ s in 𝓝[>] t, 0 < f s - k * g s := by
      rcases eq_or_lt_of_le (sub_nonneg.2 hPt.2) with h | h
      · obtain ⟨w, hw, hder⟩ := hbar t ht hpos (by linarith)
        filter_upwards [eventually_gt_of_deriv_pos hder hw] with s hs
        linarith
      · have hc : ContinuousAt (fun s => f s - k * g s) t := (hf t ht).sub ((hg t ht).const_mul k)
        exact (ContinuousAt.eventually_lt continuousAt_const hc h).filter_mono nhdsWithin_le_nhds
    refine extend_of_eventually htT ?_
    filter_upwards [e1, e2] with s h1 h2
    exact ⟨hPt.1.trans h1.le, by linarith⟩

/-- Energy variation against `dr`: `|de| ≤ K (-dr)/r²` gives `|e - e t₀| ≤ K / r`. -/
theorem abstract_energy {e r de dr : ℝ → ℝ} {K t₀ t : ℝ} (hK : 0 ≤ K) (ht : t₀ ≤ t)
    (he : ∀ s ∈ Icc t₀ t, HasDerivAt e (de s) s) (hr : ∀ s ∈ Icc t₀ t, HasDerivAt r (dr s) s)
    (hrpos : ∀ s ∈ Icc t₀ t, 0 < r s) (hdr : ∀ s ∈ Icc t₀ t, dr s ≤ 0)
    (hde : ∀ s ∈ Icc t₀ t, |de s| ≤ K * (-dr s) / r s ^ 2) :
    AntitoneOn r (Icc t₀ t) ∧ ∀ s ∈ Icc t₀ t, |e s - e t₀| ≤ K / r s := by
  have hinv : ∀ s ∈ Icc t₀ t, HasDerivAt (fun y => K * (r y)⁻¹) (K * (-dr s / r s ^ 2)) s :=
    fun s hs => ((hr s hs).inv (hrpos s hs).ne').const_mul K
  have hm : ∀ s ∈ Icc t₀ t, |de s| ≤ K * (-dr s / r s ^ 2) := by
    intro s hs; rw [← mul_div_assoc]; exact hde s hs
  have hcont : ∀ {F : ℝ → ℝ}, (∀ s ∈ Icc t₀ t, ∃ d, HasDerivAt F d s) → ContinuousOn F (Icc t₀ t) :=
    fun h s hs => (h s hs).elim fun d hd => hd.continuousAt.continuousWithinAt
  have hdiff : ∀ {F : ℝ → ℝ}, (∀ s ∈ Icc t₀ t, ∃ d, HasDerivAt F d s) →
      DifferentiableOn ℝ F (interior (Icc t₀ t)) :=
    fun h s hs => (h s (interior_subset hs)).elim fun d hd => hd.differentiableAt.differentiableWithinAt
  have hanti : AntitoneOn r (Icc t₀ t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc t₀ t) (hcont fun s hs => ⟨_, hr s hs⟩)
      (hdiff fun s hs => ⟨_, hr s hs⟩) (fun s hs => by
        rw [(hr s (interior_subset hs)).deriv]; exact hdr s (interior_subset hs))
  refine ⟨hanti, ?_⟩
  have h1 : ∀ s ∈ Icc t₀ t, HasDerivAt (fun y => e y - K * (r y)⁻¹)
      (de s - K * (-dr s / r s ^ 2)) s := fun s hs => (he s hs).sub (hinv s hs)
  have h2 : ∀ s ∈ Icc t₀ t, HasDerivAt (fun y => e y + K * (r y)⁻¹)
      (de s + K * (-dr s / r s ^ 2)) s := fun s hs => (he s hs).add (hinv s hs)
  have a1 : AntitoneOn (fun y => e y - K * (r y)⁻¹) (Icc t₀ t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc t₀ t) (hcont fun s hs => ⟨_, h1 s hs⟩)
      (hdiff fun s hs => ⟨_, h1 s hs⟩) (fun s hs => by
        rw [(h1 s (interior_subset hs)).deriv]
        have := (abs_le.1 (hm s (interior_subset hs))).2
        linarith)
  have a2 : MonotoneOn (fun y => e y + K * (r y)⁻¹) (Icc t₀ t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc t₀ t) (hcont fun s hs => ⟨_, h2 s hs⟩)
      (hdiff fun s hs => ⟨_, h2 s hs⟩) (fun s hs => by
        rw [(h2 s (interior_subset hs)).deriv]
        have := (abs_le.1 (hm s (interior_subset hs))).1
        linarith)
  intro s hs
  have h0 : t₀ ∈ Icc t₀ t := ⟨le_rfl, ht⟩
  have b1 := a1 h0 hs hs.1
  have b2 := a2 h0 hs hs.1
  beta_reduce at b1 b2
  have c1 : 0 ≤ K * (r t₀)⁻¹ := mul_nonneg hK (inv_nonneg.2 (hrpos t₀ h0).le)
  rw [div_eq_mul_inv, abs_le]
  constructor <;> linarith

/-! ### Persistence: bootstrap and cone -/

/-- The conclusions of the persistence theorem on `[t₀, t₁]`. -/
def PersistConcl (a c ε k E D : ℝ) (ζ : ℝ → HState) (t₀ t₁ : ℝ) : Prop :=
  (∀ t ∈ Icc t₀ t₁, k * antiAngle (ζ t) ≤ Jq a c (ζ t)) ∧
  StrictMonoOn (fun t => antiAngle (ζ t)) (Icc t₀ t₁) ∧
  StrictAntiOn (fun t => rr (ζ t)) (Icc t₀ t₁) ∧
  (∀ t ∈ Icc t₀ t₁, |eKep1 a ε (ζ t) - eKep1 a ε (ζ t₀)| ≤ D * ε / rr (ζ t) ∧
      |eKep2 c ε (ζ t) - eKep2 c ε (ζ t₀)| ≤ D * ε / rr (ζ t)) ∧
  (∀ t ∈ Icc t₀ t₁, |rr (ζ t) * eKep1 a ε (ζ t)| ≤ E ∧ |rr (ζ t) * eKep2 c ε (ζ t)| ≤ E) ∧
  (∀ t ∈ Icc t₀ t₁, Strip (Bbd a c E) (ζ t) ∧ nu1 (ζ t) ≤ Bbd a c E ∧ nu2 (ζ t) ≤ Bbd a c E ∧
      |Aq (ζ t)| ≤ Bbd a c E ∧ |Cq (ζ t)| ≤ Bbd a c E)

theorem tidal_to_dr {X D₂ ε B A C r rD : ℝ} (hr : 0 < r) (hD : 0 ≤ D₂) (hε : 0 ≤ ε)
    (hB : 0 ≤ B) (hA : |A| ≤ B) (hC : |C| ≤ B) (hrD : rD ≤ -(1 / (2 * Real.sqrt r)))
    (hX : X ≤ D₂ * ε * (B + |A| + |C|) / (r ^ 2 * Real.sqrt r)) :
    X ≤ 6 * D₂ * B * ε * (-rD) / r ^ 2 := by
  have hρ : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
  have h1 : D₂ * ε * (B + |A| + |C|) / (r ^ 2 * Real.sqrt r) ≤
      D₂ * ε * (3 * B) / (r ^ 2 * Real.sqrt r) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      (by positivity)
  have h2 : 6 * D₂ * B * ε * (1 / (2 * Real.sqrt r)) / r ^ 2 ≤ 6 * D₂ * B * ε * (-rD) / r ^ 2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      (by positivity)
  have h3 : D₂ * ε * (3 * B) / (r ^ 2 * Real.sqrt r) =
      6 * D₂ * B * ε * (1 / (2 * Real.sqrt r)) / r ^ 2 := by
    field_simp; ring
  linarith

theorem contAt_rE {a c ε : ℝ} {ζ : ℝ → HState} {t : ℝ}
    (h : HasDerivAt ζ (helioField a c ε (ζ t)) t) (hG : Geo (ζ t)) :
    ContinuousAt (fun s => rr (ζ s) * eKep1 a ε (ζ s)) t ∧
      ContinuousAt (fun s => rr (ζ s) * eKep2 c ε (ζ s)) t :=
  ⟨(hasDerivAt_rr h hG.1 hG.2.1).continuousAt.mul (hasDerivAt_eKep1 h hG.1).continuousAt,
    (hasDerivAt_rr h hG.1 hG.2.1).continuousAt.mul (hasDerivAt_eKep2 h hG.2.1).continuousAt⟩

theorem persistence_core {a c ε k E D₂ : ℝ} {ζ : ℝ → HState} {t₀ t₁ : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hE : 0 < E) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hD₂ : 0 ≤ D₂)
    (hsmall : 6 * D₂ * Bbd a c E * ε ≤ E / 4) (ht : t₀ ≤ t₁)
    (hζ : ∀ t ∈ Icc t₀ t₁, HasDerivAt ζ (helioField a c ε (ζ t)) t)
    (hG : ∀ t ∈ Icc t₀ t₁, Geo (ζ t))
    (hcb : ∀ t ∈ Icc t₀ t₁, Strip (Bbd a c E) (ζ t) → 0 < antiAngle (ζ t) →
      Jq a c (ζ t) = k * antiAngle (ζ t) →
      ∃ w, 0 < w ∧ HasDerivAt (fun s => Jq a c (ζ s) - k * antiAngle (ζ s)) w t)
    (hrt : ∀ t ∈ Icc t₀ t₁, Strip (Bbd a c E) (ζ t) → 0 < antiAngle (ζ t) →
      k * antiAngle (ζ t) ≤ Jq a c (ζ t) → 0 < angleRate (ζ t))
    (htw : ∀ t ∈ Icc t₀ t₁, Strip (Bbd a c E) (ζ t) →
      (HasDerivAt (eKep1 a ε ∘ ζ) (eDot1 c ε (ζ t)) t ∧
        |eDot1 c ε (ζ t)| ≤ D₂ * ε * (Bbd a c E + |Aq (ζ t)| + |Cq (ζ t)|) /
          (rr (ζ t) ^ 2 * Real.sqrt (rr (ζ t)))) ∧
      (HasDerivAt (eKep2 c ε ∘ ζ) (eDot2 a ε (ζ t)) t ∧
        |eDot2 a ε (ζ t)| ≤ D₂ * ε * (Bbd a c E + |Aq (ζ t)| + |Cq (ζ t)|) /
          (rr (ζ t) ^ 2 * Real.sqrt (rr (ζ t)))) ∧
      (HasDerivAt (fun s => rr (ζ s)) (rDot (ζ t)) t ∧
        rDot (ζ t) ≤ -(1 / (2 * Real.sqrt (rr (ζ t))))))
    (hδ0 : 0 < antiAngle (ζ t₀)) (hJ0 : k * antiAngle (ζ t₀) ≤ Jq a c (ζ t₀))
    (hE1 : |rr (ζ t₀) * eKep1 a ε (ζ t₀)| ≤ E / 2)
    (hE2 : |rr (ζ t₀) * eKep2 c ε (ζ t₀)| ≤ E / 2) :
    PersistConcl a c ε k E (6 * D₂ * Bbd a c E) ζ t₀ t₁ := by
  set B := Bbd a c E with hB
  have hB0 : 0 ≤ B := by rw [hB]; unfold Bbd; linarith
  set K := 6 * D₂ * B * ε with hK
  have hK0 : 0 ≤ K := by positivity
  let En : ℝ → Prop := fun s =>
    |rr (ζ s) * eKep1 a ε (ζ s)| ≤ E ∧ |rr (ζ s) * eKep2 c ε (ζ s)| ≤ E
  have hStrip : ∀ t ∈ Icc t₀ t₁, En t → Strip B (ζ t) := fun t htI hEn => by
    obtain ⟨h1, h2, -⟩ := energy_bound ha hc hε hε1 hE.le (hG t htI) hEn.1 hEn.2
    exact strip_of_geo (hG t htI) h1 h2
  have hAC : ∀ t ∈ Icc t₀ t₁, En t → |Aq (ζ t)| ≤ B ∧ |Cq (ζ t)| ≤ B := fun t htI hEn => by
    obtain ⟨-, -, h3, h4⟩ := energy_bound ha hc hε hε1 hE.le (hG t htI) hEn.1 hEn.2
    exact ⟨h3, h4⟩
  have key : ∀ t ∈ Icc t₀ t₁, (∀ s ∈ Icc t₀ t, En s) →
      (∀ s ∈ Icc t₀ t, Strip B (ζ s)) ∧
      (∀ s ∈ Icc t₀ t, antiAngle (ζ t₀) ≤ antiAngle (ζ s) ∧
        k * antiAngle (ζ s) ≤ Jq a c (ζ s)) ∧
      (∀ s ∈ Icc t₀ t, |eKep1 a ε (ζ s) - eKep1 a ε (ζ t₀)| ≤ K / rr (ζ s) ∧
        |eKep2 c ε (ζ s) - eKep2 c ε (ζ t₀)| ≤ K / rr (ζ s)) ∧
      (∀ s ∈ Icc t₀ t, |rr (ζ s) * eKep1 a ε (ζ s)| ≤ E / 2 + K ∧
        |rr (ζ s) * eKep2 c ε (ζ s)| ≤ E / 2 + K) := by
    intro t htI hEn
    have htI' : ∀ s ∈ Icc t₀ t, s ∈ Icc t₀ t₁ := fun s hs => ⟨hs.1, hs.2.trans htI.2⟩
    have hS : ∀ s ∈ Icc t₀ t, Strip B (ζ s) := fun s hs => hStrip s (htI' s hs) (hEn s hs)
    have hCone := abstract_cone (f := fun s => Jq a c (ζ s)) (g := fun s => antiAngle (ζ s))
      (k := k) (t₀ := t₀) (T := t)
      (fun s hs => (hasDerivAt_Jq (hζ s (htI' s hs)) (hG s (htI' s hs)).1
        (hG s (htI' s hs)).2.1).continuousAt)
      (fun s hs => (hasDerivAt_angle_strip (hζ s (htI' s hs)) (hS s hs)).continuousAt)
      (fun s hs hp hk' => ⟨angleRate (ζ s), hrt s (htI' s hs) (hS s hs) hp hk',
        hasDerivAt_angle_strip (hζ s (htI' s hs)) (hS s hs)⟩)
      (fun s hs hp hJ => hcb s (htI' s hs) (hS s hs) hp hJ) hδ0 hJ0
    have hrpos : ∀ s ∈ Icc t₀ t, 0 < rr (ζ s) := fun s hs => (hG s (htI' s hs)).rr_pos
    have hdr : ∀ s ∈ Icc t₀ t, rDot (ζ s) ≤ 0 := fun s hs => by
      have h1 := (htw s (htI' s hs) (hS s hs)).2.2.2
      have h2 : 0 < Real.sqrt (rr (ζ s)) := Real.sqrt_pos.2 (hrpos s hs)
      have : 0 < 1 / (2 * Real.sqrt (rr (ζ s))) := by positivity
      linarith
    have hr : ∀ s ∈ Icc t₀ t, HasDerivAt (fun s => rr (ζ s)) (rDot (ζ s)) s :=
      fun s hs => (htw s (htI' s hs) (hS s hs)).2.2.1
    have hde1 : ∀ s ∈ Icc t₀ t, |eDot1 c ε (ζ s)| ≤ K * (-rDot (ζ s)) / rr (ζ s) ^ 2 :=
      fun s hs => tidal_to_dr (hrpos s hs) hD₂ hε hB0 (hAC s (htI' s hs) (hEn s hs)).1
        (hAC s (htI' s hs) (hEn s hs)).2 (htw s (htI' s hs) (hS s hs)).2.2.2
        (htw s (htI' s hs) (hS s hs)).1.2
    have hde2 : ∀ s ∈ Icc t₀ t, |eDot2 a ε (ζ s)| ≤ K * (-rDot (ζ s)) / rr (ζ s) ^ 2 :=
      fun s hs => tidal_to_dr (hrpos s hs) hD₂ hε hB0 (hAC s (htI' s hs) (hEn s hs)).1
        (hAC s (htI' s hs) (hEn s hs)).2 (htw s (htI' s hs) (hS s hs)).2.2.2
        (htw s (htI' s hs) (hS s hs)).2.1.2
    obtain ⟨hanti, hen1⟩ := abstract_energy (e := eKep1 a ε ∘ ζ) (r := fun s => rr (ζ s))
      (de := fun s => eDot1 c ε (ζ s)) (dr := fun s => rDot (ζ s)) hK0 htI.1
      (fun s hs => (htw s (htI' s hs) (hS s hs)).1.1) hr hrpos hdr hde1
    obtain ⟨-, hen2⟩ := abstract_energy (e := eKep2 c ε ∘ ζ) (r := fun s => rr (ζ s))
      (de := fun s => eDot2 a ε (ζ s)) (dr := fun s => rDot (ζ s)) hK0 htI.1
      (fun s hs => (htw s (htI' s hs) (hS s hs)).2.1.1) hr hrpos hdr hde2
    refine ⟨hS, hCone, fun s hs => ⟨hen1 s hs, hen2 s hs⟩, ?_⟩
    intro s hs
    have hrs := hrpos s hs
    have hrle : rr (ζ s) ≤ rr (ζ t₀) := hanti ⟨le_rfl, htI.1⟩ hs hs.1
    have gen : ∀ (e0 es : ℝ), |rr (ζ t₀) * e0| ≤ E / 2 → |es - e0| ≤ K / rr (ζ s) →
        |rr (ζ s) * es| ≤ E / 2 + K := by
      intro e0 es h0 hd
      have e1 : rr (ζ s) * es = rr (ζ s) * e0 + rr (ζ s) * (es - e0) := by ring
      have e2 : |rr (ζ s) * e0| ≤ |rr (ζ t₀) * e0| := by
        rw [abs_mul, abs_mul, abs_of_pos hrs, abs_of_pos (hrs.trans_le hrle)]
        exact mul_le_mul_of_nonneg_right hrle (abs_nonneg _)
      have e3 : |rr (ζ s) * (es - e0)| ≤ K := by
        rw [abs_mul, abs_of_pos hrs]
        calc rr (ζ s) * |es - e0| ≤ rr (ζ s) * (K / rr (ζ s)) :=
              mul_le_mul_of_nonneg_left hd hrs.le
          _ = K := by field_simp
      rw [e1]
      calc _ ≤ |rr (ζ s) * e0| + |rr (ζ s) * (es - e0)| := abs_add_le _ _
        _ ≤ E / 2 + K := by linarith
    exact ⟨gen _ _ hE1 (hen1 s hs), gen _ _ hE2 (hen2 s hs)⟩
  have hEn0 : En t₀ := ⟨hE1.trans (by linarith), hE2.trans (by linarith)⟩
  have hEnAll : ∀ t ∈ Icc t₀ t₁, En t := by
    have hind := real_induction_Ioc En (a := t₀) (b := t₁) ?_ ?_
    · intro t htI
      rcases eq_or_lt_of_le htI.1 with h | h
      · subst h; exact hEn0
      · exact hind t ⟨h, htI.2⟩
    · intro t htI hP
      have hI : t ∈ Icc t₀ t₁ := ⟨htI.1.le, htI.2⟩
      obtain ⟨c1, c2⟩ := contAt_rE (hζ t hI) (hG t hI)
      refine ⟨?_, ?_⟩
      · exact sub_nonneg.1 (nonneg_of_left
          (φ := fun s => E - |rr (ζ s) * eKep1 a ε (ζ s)|)
          (continuousAt_const.sub (continuous_abs.continuousAt.comp c1)) htI.1
          (fun s hs => sub_nonneg.2 (hP s hs).1))
      · exact sub_nonneg.1 (nonneg_of_left
          (φ := fun s => E - |rr (ζ s) * eKep2 c ε (ζ s)|)
          (continuousAt_const.sub (continuous_abs.continuousAt.comp c2)) htI.1
          (fun s hs => sub_nonneg.2 (hP s hs).2))
    · intro t htI htT hP
      have ht' : t ∈ Icc t₀ t₁ := ⟨htI.1, htT.le⟩
      have hEnT : ∀ s ∈ Icc t₀ t, En s := fun s hs => by
        rcases eq_or_lt_of_le hs.1 with h | h
        · subst h; exact hEn0
        · exact hP s ⟨h, hs.2⟩
      obtain ⟨-, -, -, hb⟩ := key t ht' hEnT
      have hbt := hb t ⟨htI.1, le_rfl⟩
      obtain ⟨c1, c2⟩ := contAt_rE (hζ t ht') (hG t ht')
      refine extend_of_eventually htT ?_
      have e1 : ∀ᶠ s in 𝓝 t, |rr (ζ s) * eKep1 a ε (ζ s)| < E :=
        (continuous_abs.continuousAt.comp c1).eventually_lt continuousAt_const
          (by have := hbt.1; simp only [Function.comp]; linarith)
      have e2 : ∀ᶠ s in 𝓝 t, |rr (ζ s) * eKep2 c ε (ζ s)| < E :=
        (continuous_abs.continuousAt.comp c2).eventually_lt continuousAt_const
          (by have := hbt.2; simp only [Function.comp]; linarith)
      filter_upwards [e1.filter_mono nhdsWithin_le_nhds, e2.filter_mono nhdsWithin_le_nhds]
        with s h1 h2 using ⟨h1.le, h2.le⟩
  obtain ⟨hS, hCone, hEv, hEb⟩ := key t₁ ⟨ht, le_rfl⟩ hEnAll
  have hrate : ∀ s ∈ Icc t₀ t₁, 0 < angleRate (ζ s) := fun s hs =>
    hrt s hs (hS s hs) (lt_of_lt_of_le hδ0 (hCone s hs).1) (hCone s hs).2
  have hdA : ∀ s ∈ Icc t₀ t₁, HasDerivAt (fun t => antiAngle (ζ t)) (angleRate (ζ s)) s :=
    fun s hs => hasDerivAt_angle_strip (hζ s hs) (hS s hs)
  have hdr : ∀ s ∈ Icc t₀ t₁, HasDerivAt (fun t => rr (ζ t)) (rDot (ζ s)) s :=
    fun s hs => (htw s hs (hS s hs)).2.2.1
  refine ⟨fun s hs => (hCone s hs).2, ?_, ?_, ?_, ?_, ?_⟩
  · refine strictMonoOn_of_deriv_pos (convex_Icc t₀ t₁)
      (fun s hs => (hdA s hs).continuousAt.continuousWithinAt) ?_
    intro s hs
    have hs' := interior_subset hs
    rw [(hdA s hs').deriv]
    exact hrate s hs'
  · refine strictAntiOn_of_deriv_neg (convex_Icc t₀ t₁)
      (fun s hs => (hdr s hs).continuousAt.continuousWithinAt) ?_
    intro s hs
    have hs' := interior_subset hs
    rw [(hdr s hs').deriv]
    have h1 := (htw s hs' (hS s hs')).2.2.2
    have h2 : 0 < Real.sqrt (rr (ζ s)) := Real.sqrt_pos.2 (hG s hs').rr_pos
    have : 0 < 1 / (2 * Real.sqrt (rr (ζ s))) := by positivity
    linarith
  · intro s hs
    exact hEv s hs
  · intro s hs
    exact hEnAll s hs
  · intro s hs
    obtain ⟨-, -, h3, h4⟩ := energy_bound ha hc hε hε1 hE.le (hG s hs) (hEnAll s hs).1
      (hEnAll s hs).2
    exact ⟨hS s hs, (hS s hs).2.2.2.2.2.2.2.1, (hS s hs).2.2.2.2.2.2.2.2.2, h3, h4⟩

/-- **Persistence theorem** (bootstrap + cone).  For `a, c > 0` there is `k₀ > 0` (from
`cone_barrier`) such that for `0 < k ≤ k₀` and `E > 0` there are `ε₃ ∈ (0, 1]` and `D > 0` such that
for `0 ≤ ε ≤ ε₃` and every solution of `helioField a c ε` with `Balance` that stays in the
geometric strip on `[t₀, t₁]`, starting in the cone with `|r e_i| ≤ E/2`, the conclusions
`PersistConcl` hold on `[t₀, t₁]`: the cone `J ≥ kδ` persists, `δ` is strictly increasing, `r`
strictly decreasing, `|e_i(t) - e_i(t₀)| ≤ D ε / r(t)`, `|r e_i| ≤ E`, `ν_i, |A|, |C| ≤ B(E)`.
(`HelioFree` is implied by `Geo`; the hypothesis `r(t₀) ≤ 1` is not needed.) -/
theorem persistence (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ∃ k₀ > (0 : ℝ), ∀ (k E : ℝ), 0 < k → k ≤ k₀ → 0 < E →
      ∃ ε₃ > (0 : ℝ), ε₃ ≤ 1 ∧ ∃ D > (0 : ℝ), ∀ (ε : ℝ) (ζ : ℝ → HState) (t₀ t₁ : ℝ),
        0 ≤ ε → ε ≤ ε₃ → t₀ ≤ t₁ →
        (∀ t ∈ Icc t₀ t₁, HasDerivAt ζ (helioField a c ε (ζ t)) t) →
        (∀ t ∈ Icc t₀ t₁, Balance a c ε (ζ t)) →
        (∀ t ∈ Icc t₀ t₁, Geo (ζ t)) →
        0 < antiAngle (ζ t₀) → k * antiAngle (ζ t₀) ≤ Jq a c (ζ t₀) →
        |rr (ζ t₀) * eKep1 a ε (ζ t₀)| ≤ E / 2 → |rr (ζ t₀) * eKep2 c ε (ζ t₀)| ≤ E / 2 →
        PersistConcl a c ε k E D ζ t₀ t₁ := by
  obtain ⟨k₀, hk₀, hbar⟩ := cone_barrier a c ha hc
  obtain ⟨d₀, hd₀, D₀, hD₀, hang⟩ := angle_rate_bounds a c ha hc
  obtain ⟨D₂, hD₂, htwf⟩ := tidal_work_flow a c ha hc
  refine ⟨k₀, hk₀, ?_⟩
  intro k E hk hkk hE
  have hB : 0 < Bbd a c E := by unfold Bbd; linarith
  obtain ⟨ε₂, hε₂, hb⟩ := hbar (Bbd a c E) k hk hkk
  obtain ⟨ε₁, hε₁, hr⟩ := hang (Bbd a c E) k hk
  have hD : 0 < 6 * D₂ * Bbd a c E := by positivity
  refine ⟨min (min ε₁ ε₂) (min 1 (E / (4 * (6 * D₂ * Bbd a c E)))), ?_, ?_,
    6 * D₂ * Bbd a c E, hD, ?_⟩
  · exact lt_min (lt_min hε₁ hε₂) (lt_min one_pos (by positivity))
  · exact (min_le_right _ _).trans (min_le_left _ _)
  intro ε ζ t₀ t₁ hε hεm ht hζ hbal hG hδ0 hJ0 hE1 hE2
  have hεa : ε ≤ ε₁ := (hεm.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hεb : ε ≤ ε₂ := (hεm.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hε1 : ε ≤ 1 := (hεm.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hεc : ε ≤ E / (4 * (6 * D₂ * Bbd a c E)) :=
    (hεm.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hsmall : 6 * D₂ * Bbd a c E * ε ≤ E / 4 := by
    rw [le_div_iff₀ (by positivity)] at hεc
    nlinarith
  refine persistence_core ha hc hE hε hε1 hD₂.le hsmall ht hζ hG ?_ ?_ ?_ hδ0 hJ0 hE1 hE2
  · intro t htI hst hδ hJ
    obtain ⟨w, -, hw0, hder⟩ := hb ε ζ t hε hεb (hζ t htI) hst (hbal t htI) hδ hJ
    exact ⟨w, hw0, hder⟩
  · intro t htI hst hδ hJ
    obtain ⟨hlow, -⟩ := hr ε (ζ t) hε hεa hst (hbal t htI) hδ hJ
    have hr0 := (hG t htI).rr_pos
    have hρ : 0 < Real.sqrt (rr (ζ t)) := Real.sqrt_pos.2 hr0
    have hJ0' : 0 < Jq a c (ζ t) := lt_of_lt_of_le (mul_pos hk hδ) hJ
    have : 0 < d₀ * Jq a c (ζ t) / (rr (ζ t) * Real.sqrt (rr (ζ t))) := by positivity
    linarith
  · intro t htI hst
    exact htwf (Bbd a c E) ε ζ t hε (hζ t htI) hst

/-! ### Topology of the geometric strip -/

/-- The interior of the geometric strip (all inequalities strict). -/
def GeoInt (s : HState) : Prop :=
  1 / 2 < ‖s.1‖ / ‖s.2.2.1‖ ∧ ‖s.1‖ / ‖s.2.2.1‖ < 2 ∧ 0 < antiAngle s ∧ antiAngle s < 1 / 10 ∧
    1 / 2 < nu1 s ∧ 1 / 2 < nu2 s

theorem GeoInt.geo {s : HState} (h : GeoInt s) (hu : s.1 ≠ 0) (hv : s.2.2.1 ≠ 0) : Geo s :=
  ⟨hu, hv, h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.1.le, h.2.2.2.2.1.le, h.2.2.2.2.2.le⟩

theorem continuousAt_rr (x : HState) : ContinuousAt rr x := by
  unfold rr; fun_prop

theorem continuousAt_ratio {x : HState} (hv : x.2.2.1 ≠ 0) :
    ContinuousAt (fun s : HState => ‖s.1‖ / ‖s.2.2.1‖) x := by
  have h1 : ContinuousAt (fun s : HState => ‖s.1‖) x := by fun_prop
  have h2 : ContinuousAt (fun s : HState => ‖s.2.2.1‖) x := by fun_prop
  exact h1.div h2 (norm_ne_zero_iff.2 hv)

theorem continuousAt_nu1 {x : HState} (hu : x.1 ≠ 0) : ContinuousAt nu1 x := by
  have h1 : ContinuousAt (fun s : HState => (star s.1 * s.2.1).re) x := by fun_prop
  have h2 : ContinuousAt (fun s : HState => ‖s.1‖) x := by fun_prop
  have h3 := h1.div h2 (norm_ne_zero_iff.2 hu)
  have h4 := ((continuousAt_rr x).sqrt.neg).mul h3
  exact h4

theorem continuousAt_nu2 {x : HState} (hv : x.2.2.1 ≠ 0) : ContinuousAt nu2 x := by
  have h1 : ContinuousAt (fun s : HState => (star s.2.2.1 * s.2.2.2).re) x := by fun_prop
  have h2 : ContinuousAt (fun s : HState => ‖s.2.2.1‖) x := by fun_prop
  have h3 := h1.div h2 (norm_ne_zero_iff.2 hv)
  have h4 := ((continuousAt_rr x).sqrt.neg).mul h3
  exact h4

theorem continuousAt_antiAngle {x : HState} (hs : -(star x.1 * x.2.2.1) ∈ Complex.slitPlane) :
    ContinuousAt antiAngle x := by
  have h1 : ContinuousAt (fun s : HState => -(star s.1 * s.2.2.1)) x := by fun_prop
  exact ContinuousAt.comp (g := Complex.arg) (f := fun s : HState => -(star s.1 * s.2.2.1))
    (Complex.continuousAt_arg hs) h1

theorem geo_re_lower {s : HState} (h : Geo s) :
    ‖s.1‖ * ‖s.2.2.1‖ / 2 ≤ -(star s.1 * s.2.2.1).re := by
  obtain ⟨hre, -⟩ := polar_re_im s.1 s.2.2.1
  have hδ0 : 0 ≤ antiAngle s := h.2.2.2.2.1
  have hδ1 : antiAngle s ≤ 1 / 10 := h.2.2.2.2.2.1
  have hc : 1 / 2 ≤ Real.cos (antiAngle s) := by
    have := Real.one_sub_sq_div_two_le_cos (x := antiAngle s)
    nlinarith
  have p1 : 0 ≤ ‖s.1‖ := norm_nonneg _
  have p2 : 0 ≤ ‖s.2.2.1‖ := norm_nonneg _
  have e : -(star s.1 * s.2.2.1).re = ‖s.1‖ * ‖s.2.2.1‖ * Real.cos (antiAngle s) := by
    unfold antiAngle; rw [hre]; ring
  rw [e]
  nlinarith [mul_nonneg p1 p2]

theorem geo_of_limit {ι : Type*} {F : Filter ι} [F.NeBot] {z : ι → HState} {x : HState}
    (hz : Tendsto z F (𝓝 x)) (hu : x.1 ≠ 0) (hv : x.2.2.1 ≠ 0)
    (hG : ∀ᶠ i in F, Geo (z i)) : Geo x := by
  have hre : ‖x.1‖ * ‖x.2.2.1‖ / 2 ≤ -(star x.1 * x.2.2.1).re := by
    have hc : ContinuousAt (fun s : HState => -(star s.1 * s.2.2.1).re - ‖s.1‖ * ‖s.2.2.1‖ / 2) x := by
      fun_prop
    have := ge_of_tendsto (hc.tendsto.comp hz)
      (hG.mono fun i hi => sub_nonneg.2 (geo_re_lower hi))
    linarith
  have p1 : 0 < ‖x.1‖ := norm_pos_iff.2 hu
  have p2 : 0 < ‖x.2.2.1‖ := norm_pos_iff.2 hv
  have hslit : -(star x.1 * x.2.2.1) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    left
    rw [Complex.neg_re]
    nlinarith [mul_pos p1 p2]
  have t1 : Tendsto (fun i => ‖(z i).1‖ / ‖(z i).2.2.1‖) F (𝓝 (‖x.1‖ / ‖x.2.2.1‖)) :=
    (continuousAt_ratio hv).tendsto.comp hz
  have t2 : Tendsto (fun i => antiAngle (z i)) F (𝓝 (antiAngle x)) :=
    (continuousAt_antiAngle hslit).tendsto.comp hz
  have t3 : Tendsto (fun i => nu1 (z i)) F (𝓝 (nu1 x)) := (continuousAt_nu1 hu).tendsto.comp hz
  have t4 : Tendsto (fun i => nu2 (z i)) F (𝓝 (nu2 x)) := (continuousAt_nu2 hv).tendsto.comp hz
  exact ⟨hu, hv, ge_of_tendsto t1 (hG.mono fun i hi => hi.2.2.1),
    le_of_tendsto t1 (hG.mono fun i hi => hi.2.2.2.1),
    ge_of_tendsto t2 (hG.mono fun i hi => hi.2.2.2.2.1),
    le_of_tendsto t2 (hG.mono fun i hi => hi.2.2.2.2.2.1),
    ge_of_tendsto t3 (hG.mono fun i hi => hi.2.2.2.2.2.2.1),
    ge_of_tendsto t4 (hG.mono fun i hi => hi.2.2.2.2.2.2.2)⟩

theorem geo_eventually_of_int {x : HState} (hx : Geo x) (hi : GeoInt x) :
    ∀ᶠ s in 𝓝 x, Geo s := by
  have hS := strip_of_geo' hx
  have hslit := strip_slit hS
  have c0 : ContinuousAt (fun s : HState => s.1) x := by fun_prop
  have c1 : ContinuousAt (fun s : HState => s.2.2.1) x := by fun_prop
  have e0 : ∀ᶠ s in 𝓝 x, s.1 ≠ 0 := c0.eventually_ne hx.1
  have e1 : ∀ᶠ s in 𝓝 x, s.2.2.1 ≠ 0 := c1.eventually_ne hx.2.1
  have r := continuousAt_ratio hx.2.1
  have a1 := continuousAt_antiAngle hslit
  have n1 := continuousAt_nu1 hx.1
  have n2 := continuousAt_nu2 hx.2.1
  have f1 : ∀ᶠ s in 𝓝 x, 1 / 2 < ‖s.1‖ / ‖s.2.2.1‖ :=
    continuousAt_const.eventually_lt r hi.1
  have f2 : ∀ᶠ s in 𝓝 x, ‖s.1‖ / ‖s.2.2.1‖ < 2 := r.eventually_lt continuousAt_const hi.2.1
  have f3 : ∀ᶠ s in 𝓝 x, 0 < antiAngle s := continuousAt_const.eventually_lt a1 hi.2.2.1
  have f4 : ∀ᶠ s in 𝓝 x, antiAngle s < 1 / 10 :=
    a1.eventually_lt continuousAt_const hi.2.2.2.1
  have f5 : ∀ᶠ s in 𝓝 x, 1 / 2 < nu1 s := continuousAt_const.eventually_lt n1 hi.2.2.2.2.1
  have f6 : ∀ᶠ s in 𝓝 x, 1 / 2 < nu2 s := continuousAt_const.eventually_lt n2 hi.2.2.2.2.2
  filter_upwards [e0, e1, f1, f2, f3, f4, f5, f6] with s h0 h1 g1 g2 g3 g4 g5 g6
  exact ⟨h0, h1, g1.le, g2.le, g3.le, g4.le, g5.le, g6.le⟩

theorem im_syzygy (s : HState) :
    (star s.1 * s.2.2.1).im = -(‖s.1‖ * ‖s.2.2.1‖ * Real.sin (antiAngle s)) :=
  (polar_re_im s.1 s.2.2.1).2

/-- **First exit before the next syzygy.**  If the solution exists on `[t₀, t₂]`, is
collision-free with `Balance`, `ζ t₀` is interior to the geometric strip, starts in the cone with
`|r e_i| ≤ E/2`, and `Im (conj u v) = 0` at `t₂`, then there is `t_e ∈ (t₀, t₂)` such that
`ζ` stays in the geometric strip on `[t₀, t_e]`, `ζ t_e` is on its boundary, and the persistence
conclusions hold on `[t₀, t_e]`.  (The hypothesis `Im (conj u v) ≠ 0` on `(t₀, t₂)` is not needed.) -/
theorem first_exit (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ∃ k₀ > (0 : ℝ), ∀ (k E : ℝ), 0 < k → k ≤ k₀ → 0 < E →
      ∃ ε₃ > (0 : ℝ), ε₃ ≤ 1 ∧ ∃ D > (0 : ℝ), ∀ (ε : ℝ) (ζ : ℝ → HState) (t₀ t₂ : ℝ),
        0 ≤ ε → ε ≤ ε₃ → t₀ < t₂ →
        (∀ t ∈ Icc t₀ t₂, HasDerivAt ζ (helioField a c ε (ζ t)) t) →
        (∀ t ∈ Icc t₀ t₂, HelioFree (ζ t)) →
        (∀ t ∈ Icc t₀ t₂, Balance a c ε (ζ t)) →
        (star (ζ t₂).1 * (ζ t₂).2.2.1).im = 0 →
        GeoInt (ζ t₀) → k * antiAngle (ζ t₀) ≤ Jq a c (ζ t₀) →
        |rr (ζ t₀) * eKep1 a ε (ζ t₀)| ≤ E / 2 → |rr (ζ t₀) * eKep2 c ε (ζ t₀)| ≤ E / 2 →
        ∃ t_e ∈ Ioo t₀ t₂, (∀ t ∈ Icc t₀ t_e, Geo (ζ t)) ∧
          (‖(ζ t_e).1‖ / ‖(ζ t_e).2.2.1‖ = 1 / 2 ∨ ‖(ζ t_e).1‖ / ‖(ζ t_e).2.2.1‖ = 2 ∨
            antiAngle (ζ t_e) = 1 / 10 ∨ nu1 (ζ t_e) = 1 / 2 ∨ nu2 (ζ t_e) = 1 / 2) ∧
          PersistConcl a c ε k E D ζ t₀ t_e := by
  obtain ⟨k₀, hk₀, hP⟩ := persistence a c ha hc
  refine ⟨k₀, hk₀, ?_⟩
  intro k E hk hkk hE
  obtain ⟨ε₃, hε₃, hε31, D, hD, hpers⟩ := hP k E hk hkk hE
  refine ⟨ε₃, hε₃, hε31, D, hD, ?_⟩
  intro ε ζ t₀ t₂ hε hεε ht hζ hfree hbal hsyz hint hJ0 hE1 hE2
  by_contra hno
  have hG0 : Geo (ζ t₀) := hint.geo (hfree t₀ ⟨le_rfl, ht.le⟩).1 (hfree t₀ ⟨le_rfl, ht.le⟩).2.1
  have hind := real_induction_Ioc (fun s => Geo (ζ s)) (a := t₀) (b := t₂) ?_ ?_
  · -- contradiction at the next syzygy
    have hGall : ∀ t ∈ Icc t₀ t₂, Geo (ζ t) := by
      intro t htI
      rcases eq_or_lt_of_le htI.1 with h | h
      · subst h; exact hG0
      · exact hind t ⟨h, htI.2⟩
    obtain ⟨-, hmono, -⟩ := hpers ε ζ t₀ t₂ hε hεε ht.le hζ hbal hGall hint.2.2.1 hJ0 hE1 hE2
    have hlt := hmono ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht
    have hG2 := hGall t₂ ⟨ht.le, le_rfl⟩
    have hδ : 0 < antiAngle (ζ t₂) := lt_trans hint.2.2.1 hlt
    have hsin : 0 < Real.sin (antiAngle (ζ t₂)) :=
      Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [hG2.2.2.2.2.2.1, Real.pi_gt_three])
    rw [im_syzygy] at hsyz
    have p1 : 0 < ‖(ζ t₂).1‖ := norm_pos_iff.2 hG2.1
    have p2 : 0 < ‖(ζ t₂).2.2.1‖ := norm_pos_iff.2 hG2.2.1
    have : 0 < ‖(ζ t₂).1‖ * ‖(ζ t₂).2.2.1‖ * Real.sin (antiAngle (ζ t₂)) := by positivity
    linarith
  · intro t htI hP
    have hI : t ∈ Icc t₀ t₂ := ⟨htI.1.le, htI.2⟩
    refine geo_of_limit (F := 𝓝[<] t) (z := ζ) ?_ (hfree t hI).1 (hfree t hI).2.1 ?_
    · exact (hζ t hI).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT htI.1] with s hs using hP s hs
  · intro t htI htT hP
    have ht' : t ∈ Icc t₀ t₂ := ⟨htI.1, htT.le⟩
    have hGt : ∀ s ∈ Icc t₀ t, Geo (ζ s) := fun s hs => by
      rcases eq_or_lt_of_le hs.1 with h | h
      · subst h; exact hG0
      · exact hP s ⟨h, hs.2⟩
    by_cases hI : GeoInt (ζ t)
    · refine extend_of_eventually htT ?_
      have := (hζ t ht').continuousAt.tendsto.eventually (geo_eventually_of_int (hGt t ⟨htI.1, le_rfl⟩) hI)
      exact this.filter_mono nhdsWithin_le_nhds
    · exfalso
      have htt : t₀ < t := by
        rcases eq_or_lt_of_le htI.1 with h | h
        · subst h; exact absurd hint hI
        · exact h
      have hsub : ∀ s ∈ Icc t₀ t, s ∈ Icc t₀ t₂ := fun s hs => ⟨hs.1, hs.2.trans htT.le⟩
      have hpe := hpers ε ζ t₀ t hε hεε htt.le (fun s hs => hζ s (hsub s hs))
        (fun s hs => hbal s (hsub s hs)) hGt hint.2.2.1 hJ0 hE1 hE2
      have hGtt := hGt t ⟨htI.1, le_rfl⟩
      refine hno ⟨t, ⟨htt, htT⟩, hGt, ?_, hpe⟩
      by_contra hb
      push Not at hb
      obtain ⟨b1, b2, b3, b4, b5⟩ := hb
      have hδ : 0 < antiAngle (ζ t) := lt_trans hint.2.2.1 (hpe.2.1 ⟨le_rfl, htt.le⟩ ⟨htt.le, le_rfl⟩ htt)
      exact hI ⟨lt_of_le_of_ne hGtt.2.2.1 (Ne.symm b1), lt_of_le_of_ne hGtt.2.2.2.1 b2, hδ,
        lt_of_le_of_ne hGtt.2.2.2.2.2.1 b3, lt_of_le_of_ne hGtt.2.2.2.2.2.2.1 (Ne.symm b4),
        lt_of_le_of_ne hGtt.2.2.2.2.2.2.2 (Ne.symm b5)⟩

end ACS4
