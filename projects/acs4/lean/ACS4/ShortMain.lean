import ACS4.ShortBridge
import ACS4.ShortACSProblem4

/-!
# ShortMain: Theorem A at negative energy, and Corollary B

`short_dominantMiddleExclusion` (the explicit threshold `ε₀ = 1 / (100 (a + c))`, from
`short_exclusion`), `short_exclusion_neg` (Theorem A at every negative energy with the explicit
bound), and the negative answer to ACS Problem 4 obtained through `acs4_negative_answer`.
-/

noncomputable section
namespace ACS4.Short

open Set

theorem short_dominantMiddleExclusion : DominantMiddleExclusion := by
  intro a c ha hc
  refine ⟨1 / (100 * (a + c)), by positivity, fun ε hε hlt => ?_⟩
  exact short_exclusion a c ε ha hc hε hlt.le

/-- **Theorem A at negative energy.** For `a, c > 0` and `0 < ε ≤ 1 / (100 (a + c))`, no solution
of negative energy with zero angular momentum at the masses `(εa, 1, εc)` has three consecutive
isolated syzygies with `B` in the middle. -/
theorem short_exclusion_neg {a c ε : ℝ} (ha : 0 < a) (hc : 0 < c) (hε : 0 < ε)
    (hε0 : ε ≤ 1 / (100 * (a + c))) (o : NegOrbit (dominantMass a c ε)) {a' b' L U t1 t2 t3 : ℝ}
    (hsub : Ioo a' b' ⊆ o.domain) (haL : a' ≤ L) (hL : L < t1) (h12 : t1 < t2) (h23 : t2 < t3)
    (h3U : t3 < U) (hUb : U ≤ b')
    (z1 : area (o.q t1) = 0) (z2 : area (o.q t2) = 0) (z3 : area (o.q t3) = 0)
    (gap : ∀ t ∈ Ioo L U, t ≠ t1 → t ≠ t2 → t ≠ t3 → area (o.q t) ≠ 0)
    (m1 : Middle (o.q t1) 1) (m2 : Middle (o.q t2) 1) (m3 : Middle (o.q t3) 1) : False :=
  window_false_neg_of_orbit
    (fun o₁ _ _ _ _ _ _ _ hsub haL hL h12 h23 h3U hUb z1 z2 z3 gap m1 m2 m3 =>
      short_exclusion a c ε ha hc hε hε0
        ⟨o₁, o₁.sh_realizes_three_ones (dominantMass_positive a c ε ha hc hε)
          hsub haL hL h12 h23 h3U hUb z1 z2 z3 gap m1 m2 m3⟩)
    o hsub haL hL h12 h23 h3U hUb z1 z2 z3 gap m1 m2 m3

/-- Transversality for a negative-energy solution: a zero of the area inside an open interval of
the domain that also contains a non-zero of the area has non-zero derivative (Lemma 4.1, after
rescaling to energy `-1`). -/
private theorem neg_transversal_of_nonzero {m : Mass} (hm : PositiveMass m) (o : NegOrbit m)
    {a b lo t : ℝ} (hsub : Ioo a b ⊆ o.domain) (hlo : lo ∈ Ioo a b) (ht : t ∈ Ioo a b)
    (hlo0 : area (o.q lo) ≠ 0) (hz : area (o.q t) = 0) :
    ∃ d : ℝ, d ≠ 0 ∧ HasDerivAt (fun s => area (o.q s)) d t := by
  obtain ⟨o₁, κ, lam, hκ, hl, hdom, hq⟩ := o.exists_normalized
  have har : ∀ s, area (o₁.q (κ * s)) = lam ^ 2 * area (o.q s) := by
    intro s; rw [hq, mul_div_cancel_left₀ _ hκ.ne']; exact area_smul _ _
  have hsub₁ : Ioo (κ * a) (κ * b) ⊆ o₁.domain := by
    intro s hs
    rw [hdom]
    apply hsub
    exact ⟨by rw [lt_div_iff₀ hκ]; linarith [hs.1],
      by rw [div_lt_iff₀ hκ]; linarith [hs.2]⟩
  have hmem : ∀ s ∈ Ioo a b, κ * s ∈ Ioo (κ * a) (κ * b) := fun s hs =>
    ⟨mul_lt_mul_of_pos_left hs.1 hκ, mul_lt_mul_of_pos_left hs.2 hκ⟩
  obtain ⟨d, hd0, hd⟩ := o₁.sh_transversal_of_nonzero hm hsub₁ (hmem _ hlo) (hmem _ ht)
    (by rw [har]; exact mul_ne_zero (pow_ne_zero 2 hl.ne') hlo0) (by rw [har, hz, mul_zero])
  have h1 : HasDerivAt (fun s : ℝ => κ * s) κ t := by
    simpa using (hasDerivAt_id t).const_mul κ
  have h2 : HasDerivAt (fun s : ℝ => area (o₁.q (κ * s))) (κ * d) t := by
    exact hd.scomp t h1
  have h3 := h2.const_mul ((lam ^ 2)⁻¹)
  refine ⟨(lam ^ 2)⁻¹ * (κ * d), mul_ne_zero (inv_ne_zero (pow_ne_zero 2 hl.ne'))
    (mul_ne_zero hκ.ne' hd0), ?_⟩
  refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  simp only [har]
  field_simp [pow_ne_zero 2 hl.ne']

/-- **Theorem A.** For `a, c > 0` and `0 < ε ≤ 1 / (100 (a + c))`, no solution of negative energy
with zero angular momentum at the masses `(εa, 1, εc)` has three consecutive syzygies with `B`
in the middle: syzygies `t1 < t2 < t3` in its domain such that `t2` is its only syzygy in
`(t1, t3)`. -/
theorem short_exclusion_consecutive {a c ε : ℝ} (ha : 0 < a) (hc : 0 < c) (hε : 0 < ε)
    (hε0 : ε ≤ 1 / (100 * (a + c))) (o : NegOrbit (dominantMass a c ε)) {t1 t2 t3 : ℝ}
    (h12 : t1 < t2) (h23 : t2 < t3) (hdom : Icc t1 t3 ⊆ o.domain)
    (z1 : area (o.q t1) = 0) (z2 : area (o.q t2) = 0) (z3 : area (o.q t3) = 0)
    (gap : ∀ t ∈ Ioo t1 t3, t ≠ t2 → area (o.q t) ≠ 0)
    (m1 : Middle (o.q t1) 1) (m2 : Middle (o.q t2) 1) (m3 : Middle (o.q t3) 1) : False := by
  have hm := dominantMass_positive a c ε ha hc hε
  -- the domain is open, so it contains a neighbourhood of `[t1, t3]`
  obtain ⟨δ1, hδ1, hb1⟩ := Metric.isOpen_iff.1 o.isOpen_domain t1 (hdom ⟨le_rfl, by linarith⟩)
  obtain ⟨δ3, hδ3, hb3⟩ := Metric.isOpen_iff.1 o.isOpen_domain t3 (hdom ⟨by linarith, le_rfl⟩)
  set δ := min δ1 δ3 with hδ
  have hδ0 : 0 < δ := lt_min hδ1 hδ3
  have hsub : Ioo (t1 - δ) (t3 + δ) ⊆ o.domain := by
    intro s hs
    rcases lt_or_ge s t1 with h | h
    · apply hb1
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, min_le_left δ1 δ3]
    · rcases le_or_gt s t3 with h' | h'
      · exact hdom ⟨h, h'⟩
      · apply hb3
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hs.2, min_le_right δ1 δ3]
  have hmid : area (o.q ((t1 + t2) / 2)) ≠ 0 :=
    gap _ ⟨by linarith, by linarith⟩ (by intro h; linarith)
  have hlo : (t1 + t2) / 2 ∈ Ioo (t1 - δ) (t3 + δ) := ⟨by linarith, by linarith⟩
  -- the zeros at `t1` and `t3` are transversal, hence isolated
  have iso : ∀ t, t ∈ Ioo (t1 - δ) (t3 + δ) → area (o.q t) = 0 →
      ∃ r : ℝ, 0 < r ∧ ∀ s, s ≠ t → |s - t| < r → area (o.q s) ≠ 0 := by
    intro t htI hz
    obtain ⟨d, hd0, hd⟩ := neg_transversal_of_nonzero hm o hsub hlo htI hmid hz
    have hev := hd.eventually_ne (c := 0) hd0
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨r, hr, h⟩ := hev
    exact ⟨r, hr, fun s hs hsr => h (by rw [Real.dist_eq]; exact hsr) hs⟩
  obtain ⟨r1, hr1, h1⟩ := iso t1 ⟨by linarith, by linarith⟩ z1
  obtain ⟨r3, hr3, h3⟩ := iso t3 ⟨by linarith, by linarith⟩ z3
  set r := min (min r1 r3) δ / 2 with hr
  have hr0 : 0 < r := by rw [hr]; exact half_pos (lt_min (lt_min hr1 hr3) hδ0)
  have hrr1 : r < r1 := by
    rw [hr]; linarith [min_le_left (min r1 r3) δ, min_le_left r1 r3, lt_min (lt_min hr1 hr3) hδ0]
  have hrr3 : r < r3 := by
    rw [hr]; linarith [min_le_left (min r1 r3) δ, min_le_right r1 r3, lt_min (lt_min hr1 hr3) hδ0]
  have hrδ : r < δ := by
    rw [hr]; linarith [min_le_right (min r1 r3) δ, lt_min (lt_min hr1 hr3) hδ0]
  refine short_exclusion_neg ha hc hε hε0 o (a' := t1 - δ) (b' := t3 + δ) (L := t1 - r)
    (U := t3 + r) hsub (by linarith) (by linarith) h12 h23 (by linarith) (by linarith)
    z1 z2 z3 ?_ m1 m2 m3
  intro t ht n1 n2 n3
  rcases lt_or_ge t t1 with h | h
  · exact h1 t n1 (by rw [abs_lt]; constructor <;> linarith [ht.1])
  · rcases lt_or_gt_of_ne n3 with h' | h'
    · exact gap t ⟨lt_of_le_of_ne h (Ne.symm n1), h'⟩ n2
    · exact h3 t n3 (by rw [abs_lt]; constructor <;> linarith [ht.2])

/-- Corollary B for bi-infinite sequences: for `a, c > 0` and `0 < ε ≤ 1 / (100 (a + c))`, no
negative-energy zero-angular-momentum orbit at the masses `(εa, 1, εc)` realizes (Definition 4.2)
a bi-infinite syzygy sequence containing three consecutive `1`s. -/
theorem short_bi_infinite_no_BBB {a c ε : ℝ} (ha : 0 < a) (hc : 0 < c) (hε : 0 < ε)
    (hε0 : ε ≤ 1 / (100 * (a + c))) (o : NegOrbit (dominantMass a c ε)) (w : ℤ → Body)
    (hw : ∃ k : ℤ, w k = 1 ∧ w (k + 1) = 1 ∧ w (k + 2) = 1) : ¬ RealizesBiInfinite o w := by
  obtain ⟨k, hk0, hk1, hk2⟩ := hw
  rintro ⟨hdom, times, hmono, hz, hmid⟩
  have lt : ∀ i j : ℤ, i < j → times i < times j := fun i j h => hmono h
  refine short_exclusion_neg ha hc hε hε0 o (a' := times (k - 1)) (b' := times (k + 3)) (L := times (k - 1))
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


/-- Corollary B for periodic sequences: under the same mass bound, no such orbit realizes a
periodic syzygy sequence containing three consecutive `1`s. -/
theorem short_periodic_no_BBB {a c ε : ℝ} (ha : 0 < a) (hc : 0 < c) (hε : 0 < ε)
    (hε0 : ε ≤ 1 / (100 * (a + c))) (o : NegOrbit (dominantMass a c ε)) (w : ℤ → Body)
    (hw : ∃ k : ℤ, w k = 1 ∧ w (k + 1) = 1 ∧ w (k + 2) = 1) : ¬ RealizesPeriodic o w :=
  fun hp => short_bi_infinite_no_BBB ha hc hε hε0 o w hw hp.1

/-- Corollary B for finite sequences on an interval: under the same mass bound, no such orbit
realizes, on any interval `(a', b')`, a finite syzygy sequence containing three consecutive `1`s. -/
theorem short_finite_no_BBB {a c ε : ℝ} (ha : 0 < a) (hc : 0 < c) (hε : 0 < ε)
    (hε0 : ε ≤ 1 / (100 * (a + c))) (o : NegOrbit (dominantMass a c ε)) {n : ℕ}
    (w : Fin n → Body)
    (hw : ∃ (k : ℕ) (h : k + 2 < n), w ⟨k, by omega⟩ = 1 ∧ w ⟨k + 1, by omega⟩ = 1 ∧
      w ⟨k + 2, h⟩ = 1) (a' b' : ℝ) : ¬ RealizesFiniteOn o w a' b' := by
  obtain ⟨k, hk, hk0, hk1, hk2⟩ := hw
  rintro ⟨hab, hsub, times, hmono, hmem, hz, hmid⟩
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
  refine short_exclusion_neg ha hc hε hε0 o (a' := a') (b' := b') (L := L) (U := U) (t1 := times i0)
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


/-- Corollary B for finite ACS sequences: under the same mass bound, no such orbit realizes a
finite syzygy sequence containing three consecutive `1`s by a solution asymptotic to an
equilateral total collision in both time directions. -/
theorem short_finite_acs_no_BBB {a c ε : ℝ} (ha : 0 < a) (hc : 0 < c) (hε : 0 < ε)
    (hε0 : ε ≤ 1 / (100 * (a + c))) (o : NegOrbit (dominantMass a c ε)) {n : ℕ}
    (w : Fin n → Body)
    (hw : ∃ (k : ℕ) (h : k + 2 < n), w ⟨k, by omega⟩ = 1 ∧ w ⟨k + 1, by omega⟩ = 1 ∧
      w ⟨k + 2, h⟩ = 1) : ¬ RealizesFiniteACS o w :=
  fun ⟨a', b', hf, _, _⟩ => short_finite_no_BBB ha hc hε hε0 o w hw a' b' hf

theorem short_acs4_negative_answer :
    (¬ ∀ m : Mass, PositiveMass m → ∀ w : ℤ → Body, ∃ o : NegOrbit m, RealizesBiInfinite o w) ∧
    (¬ ∀ m : Mass, PositiveMass m → ∀ w : ℤ → Body, (∃ p : ℤ, 0 < p ∧ ∀ k, w (k + p) = w k) →
      ∃ o : NegOrbit m, RealizesPeriodic o w) ∧
    (¬ ∀ m : Mass, PositiveMass m → ∀ (n : ℕ) (w : Fin n → Body),
      ∃ o : NegOrbit m, RealizesFiniteACS o w) :=
  acs4_negative_answer short_dominantMiddleExclusion

/-- **Corollary B.** For `a, c > 0` and `0 < ε ≤ 1 / (100 (a + c))`, no negative-energy
zero-angular-momentum orbit at the masses `(εa, 1, εc)` realizes a bi-infinite, periodic or
finite syzygy sequence (Definition 4.2) containing three consecutive `1`s, and consequently none
of the three universal realization statements holds. -/
theorem short_corollary_B {a c ε : ℝ} (ha : 0 < a) (hc : 0 < c) (hε : 0 < ε)
    (hε0 : ε ≤ 1 / (100 * (a + c))) :
    (∀ (o : NegOrbit (dominantMass a c ε)) (w : ℤ → Body),
        (∃ k : ℤ, w k = 1 ∧ w (k + 1) = 1 ∧ w (k + 2) = 1) →
        ¬ RealizesBiInfinite o w ∧ ¬ RealizesPeriodic o w) ∧
    (∀ (o : NegOrbit (dominantMass a c ε)) {n : ℕ} (w : Fin n → Body),
        (∃ (k : ℕ) (h : k + 2 < n), w ⟨k, by omega⟩ = 1 ∧ w ⟨k + 1, by omega⟩ = 1 ∧
          w ⟨k + 2, h⟩ = 1) →
        (∀ a' b' : ℝ, ¬ RealizesFiniteOn o w a' b') ∧ ¬ RealizesFiniteACS o w) ∧
    (¬ ∀ m : Mass, PositiveMass m → ∀ w : ℤ → Body, ∃ o : NegOrbit m, RealizesBiInfinite o w) ∧
    (¬ ∀ m : Mass, PositiveMass m → ∀ w : ℤ → Body, (∃ p : ℤ, 0 < p ∧ ∀ k, w (k + p) = w k) →
      ∃ o : NegOrbit m, RealizesPeriodic o w) ∧
    (¬ ∀ m : Mass, PositiveMass m → ∀ (n : ℕ) (w : Fin n → Body),
      ∃ o : NegOrbit m, RealizesFiniteACS o w) :=
  ⟨fun o w hw => ⟨short_bi_infinite_no_BBB ha hc hε hε0 o w hw,
      short_periodic_no_BBB ha hc hε hε0 o w hw⟩,
    fun o n w hw => ⟨fun a' b' => short_finite_no_BBB ha hc hε hε0 o w hw a' b',
      short_finite_acs_no_BBB ha hc hε hε0 o w hw⟩,
    short_acs4_negative_answer⟩

theorem short_not_universal_three : ¬ UniversalWords 3 :=
  not_universal_three_of_exclusion short_dominantMiddleExclusion

end ACS4.Short
