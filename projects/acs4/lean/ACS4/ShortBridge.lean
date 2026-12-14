import ACS4.ShortDefs
import ACS4.ShortOneSided
import ACS4.ShortSymm

/-!
# ShortBridge: from `Orbit` to the heliocentric trajectory model

Theorem A from Theorem 1.1: an orbit with `H = -1` realizing the word `BBB` gives two BB intervals sharing the radii at the middle syzygy, which
`one_sided` and `one_sided_end` contradict.  The final statement is `short_exclusion`.
-/

noncomputable section
namespace ACS4.Short
open Set Filter Topology

private theorem br_K_neg (w : ℂ) : K (-w) = -K w := by simp [K]

private theorem br_dt_comm (a b : ℂ) : dt a b = dt b a := by
  simp [dt, Complex.mul_re]; ring

private theorem br_cr_star (a b : ℂ) : cr (star a) (star b) = -cr a b := by
  simp [cr, Complex.mul_im]; ring

private theorem br_dt_star (a b : ℂ) : dt (star a) (star b) = dt a b := by
  simp [dt, Complex.mul_re]

private theorem br_force_rel (a c ε : ℝ) (q : State) :
    (force (dominantMass a c ε) q 0 - force (dominantMass a c ε) q 1,
      force (dominantMass a c ε) q 2 - force (dominantMass a c ε) q 1) =
    ((field (ε * a) (ε * c) (q 0 - q 1, 0, q 2 - q 1, 0)).2.1,
      (field (ε * a) (ε * c) (q 0 - q 1, 0, q 2 - q 1, 0)).2.2.2) := by
  have hm : ∀ (r : ℝ) (w : ℂ), (r / ‖w‖ ^ 3) • w = r • K w := by
    intro r w
    simp only [K, div_eq_mul_inv, mul_smul]
  have k1 : K (q 1 - q 0) = -K (q 0 - q 1) := by
    rw [← br_K_neg]; congr 1; ring
  have k4 : K (q 1 - q 2) = -K (q 2 - q 1) := by
    rw [← br_K_neg]; congr 1; ring
  have k2 : K (q 2 - q 0) = K ((q 2 - q 1) - (q 0 - q 1)) := by
    congr 1; ring
  have k3 : K (q 0 - q 2) = K ((q 0 - q 1) - (q 2 - q 1)) := by
    congr 1; ring
  simp only [force, Fin.sum_univ_three, dominantMass, hm, field]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, ite_true, ite_false, Fin.reduceEq, one_ne_zero]
  rw [k1, k2, k3, k4]
  refine Prod.ext ?_ ?_
  · simp only
    module
  · simp only
    module

theorem Orbit.toTraj {a c ε : ℝ} (ha : 0 < a) (hc : 0 < c) (hε : 0 < ε)
    (o : Orbit (dominantMass a c ε)) : Traj (ε * a) (ε * c) o.domain (relS o) := by
  have hpos := dominantMass_positive a c ε ha hc hε
  refine ⟨o.isOpen_domain, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have h0 := o.relative_position_deriv ht 0 1
    have h2 := o.relative_position_deriv ht 2 1
    have g0 := o.relative_velocity_deriv ht 0 1
    have g2 := o.relative_velocity_deriv ht 2 1
    have hf := br_force_rel a c ε (o.q t)
    have hf1 := congrArg Prod.fst hf
    have hf2 := congrArg Prod.snd hf
    have key : HasDerivAt (relS o)
        (o.v t 0 - o.v t 1, force (dominantMass a c ε) (o.q t) 0 -
          force (dominantMass a c ε) (o.q t) 1, o.v t 2 - o.v t 1,
          force (dominantMass a c ε) (o.q t) 2 - force (dominantMass a c ε) (o.q t) 1) t :=
      h0.prodMk (g0.prodMk (h2.prodMk g2))
    convert key using 1
    simp only [relS, field] at *
    rw [hf1, hf2]
  · have inj := o.noCollision t ht
    refine ⟨?_, ?_, ?_⟩
    · intro h
      exact absurd (inj (sub_eq_zero.1 h)) (by decide)
    · intro h
      exact absurd (inj (sub_eq_zero.1 h)) (by decide)
    · intro h
      exact absurd (inj (sub_left_inj.1 h)) (by decide)
  · have h := heliocentric_angular_constraint (dominantMass a c ε) (o.q t) (o.v t)
      (o.centered t ht) (o.zeroAngular t ht)
    simp [cross, components, dominantMass] at h
    simp only [ZAM, relS, cr]
    simp [Complex.mul_im]
    linear_combination h
  · have hb := o.relative_kinetic_bound hpos ht
    rw [potential_three] at hb
    simp only [dominantMass, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hb
    have n1 : ‖o.q t 1 - o.q t 0‖ = ‖o.q t 0 - o.q t 1‖ := norm_sub_rev _ _
    have n2 : ‖o.q t 2 - o.q t 0‖ = ‖o.q t 2 - o.q t 1 - (o.q t 0 - o.q t 1)‖ := by
      congr 1; ring
    rw [n1, n2] at hb
    simp only [EnergyBd, relS]
    have e : ε * a * 1 / ‖o.q t 0 - o.q t 1‖ + ε * a * (ε * c) / ‖o.q t 2 - o.q t 1 - (o.q t 0 - o.q t 1)‖ +
        1 * (ε * c) / ‖o.q t 2 - o.q t 1‖ =
        ε * a / ‖o.q t 0 - o.q t 1‖ + ε * c / ‖o.q t 2 - o.q t 1‖ +
        ε * a * (ε * c) / ‖o.q t 2 - o.q t 1 - (o.q t 0 - o.q t 1)‖ := by ring
    rw [e] at hb
    have e2 : ε * a + 1 + ε * c = 1 + ε * a + ε * c := by ring
    rw [e2] at hb
    have e3 : (1 : ℝ) * (ε * a * ‖o.v t 0 - o.v t 1‖ ^ 2 + ε * c * ‖o.v t 2 - o.v t 1‖ ^ 2) =
        ε * a * ‖o.v t 0 - o.v t 1‖ ^ 2 + ε * c * ‖o.v t 2 - o.v t 1‖ ^ 2 := by ring
    rw [e3] at hb
    exact hb.le

private theorem br_between (x y z : ℂ) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hxy : x ≠ y)
    (hb : y = (1 - θ) • x + θ • z) : dt (x - y) (z - y) < 0 := by
  have hrel : (1 - θ) • (x - y) + θ • (z - y) = 0 := calc
    _ = (1 - θ) • x + θ • z - y := by module
    _ = 0 := by rw [← hb]; simp
  have hre := congrArg Complex.re hrel
  have him := congrArg Complex.im hrel
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
    Complex.zero_re, Complex.zero_im] at hre him
  have hA : x - y ≠ 0 := sub_ne_zero.2 hxy
  have hN : 0 < (x - y).re ^ 2 + (x - y).im ^ 2 := by
    have := Complex.normSq_pos.2 hA
    simpa [Complex.normSq_apply, sq] using this
  have hd : dt (x - y) (z - y) = (x - y).re * (z - y).re + (x - y).im * (z - y).im := by
    simp [dt, Complex.mul_re]; ring
  have key : θ * dt (x - y) (z - y) = -((1 - θ) * ((x - y).re ^ 2 + (x - y).im ^ 2)) := by
    rw [hd]; linear_combination (x - y).re * hre + (x - y).im * him
  have := mul_pos (sub_pos.2 hθ1) hN
  by_contra hcon
  rw [not_lt] at hcon
  nlinarith

theorem sh_middle_one_dt_neg (q : State) (hq : CollisionFree q) (hmid : Middle q 1) :
    dt (q 0 - q 1) (q 2 - q 1) < 0 := by
  obtain ⟨j, k, hj, hk, hjk, θ, hθ, hθ1, hbetween⟩ := hmid
  fin_cases j <;> fin_cases k <;> try contradiction
  · exact br_between (q 0) (q 1) (q 2) hθ hθ1
      (fun h => (by decide : (0 : Body) ≠ 1) (hq h)) hbetween
  · have h := br_between (q 2) (q 1) (q 0) hθ hθ1
      (fun h => (by decide : (2 : Body) ≠ 1) (hq h)) hbetween
    rwa [br_dt_comm] at h

theorem area_eq_neg_cr (q : State) : area q = -cr (q 0 - q 1) (q 2 - q 1) := by
  simp only [area, cr, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.sub_re, Complex.sub_im]
  ring

private theorem bb_core {x y : ℝ} {I : Set ℝ} {ξ : ℝ → HS} (hT : Traj x y I ξ) {p q : ℝ}
    (hpq : p < q) (hsub : Icc p q ⊆ I)
    (hneg : ∀ t ∈ Ioo p q, cr (ξ t).1 (ξ t).2.2.1 < 0)
    (hz0 : cr (ξ p).1 (ξ p).2.2.1 = 0) (hd0 : dt (ξ p).1 (ξ p).2.2.1 < 0)
    (hzb : cr (ξ q).1 (ξ q).2.2.1 = 0) (hdb : dt (ξ q).1 (ξ q).2.2.1 < 0)
    (ht0 : cr (ξ p).2.1 (ξ p).2.2.1 + cr (ξ p).1 (ξ p).2.2.2 ≠ 0)
    (htb : cr (ξ q).2.1 (ξ q).2.2.1 + cr (ξ q).1 (ξ q).2.2.2 ≠ 0) :
    BB x y {t | p + t ∈ I} (fun t => ξ (p + t)) (q - p) := by
  have hq : p + (q - p) = q := by ring
  refine ⟨hT.shift p, by linarith, fun t ht => hsub ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    fun t ht => hneg (p + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_, ?_, ?_, ?_⟩
  · simpa using And.intro hz0 hd0
  · simpa [hq] using And.intro hzb hdb
  · simpa using ht0
  · simpa [hq] using htb

private theorem bb_of_traj {x y : ℝ} {I : Set ℝ} {ζ : ℝ → HS} (hT : Traj x y I ζ) {p q : ℝ}
    (hpq : p < q) (hsub : Icc p q ⊆ I)
    (hnz : ∀ t ∈ Ioo p q, cr (ζ t).1 (ζ t).2.2.1 ≠ 0)
    (hz0 : cr (ζ p).1 (ζ p).2.2.1 = 0) (hd0 : dt (ζ p).1 (ζ p).2.2.1 < 0)
    (hzb : cr (ζ q).1 (ζ q).2.2.1 = 0) (hdb : dt (ζ q).1 (ζ q).2.2.1 < 0)
    (ht0 : cr (ζ p).2.1 (ζ p).2.2.1 + cr (ζ p).1 (ζ p).2.2.2 ≠ 0)
    (htb : cr (ζ q).2.1 (ζ q).2.2.1 + cr (ζ q).1 (ζ q).2.2.2 ≠ 0) :
    ∃ (I' : Set ℝ) (ζ' : ℝ → HS), BB x y I' ζ' (q - p) ∧
      (∀ i, r i (ζ' 0) = r i (ζ p) ∧ rdot i (ζ' 0) = rdot i (ζ p)) ∧
      (∀ i, r i (ζ' (q - p)) = r i (ζ q) ∧ rdot i (ζ' (q - p)) = rdot i (ζ q)) := by
  have hq : p + (q - p) = q := by ring
  have hcont : ContinuousOn (fun t => cr (ζ t).1 (ζ t).2.2.1) (Ioo p q) := fun t ht =>
    (hasDerivAt_crUU hT (hsub (Ioo_subset_Icc_self ht))).continuousAt.continuousWithinAt
  have hm : (p + q) / 2 ∈ Ioo p q := ⟨by linarith, by linarith⟩
  rcases lt_or_gt_of_ne (hnz _ hm) with hn | hpos
  · have hall : ∀ t ∈ Ioo p q, cr (ζ t).1 (ζ t).2.2.1 < 0 := by
      intro t ht
      rcases lt_or_gt_of_ne (hnz t ht) with h | h
      · exact h
      · exfalso
        obtain ⟨s, hs, hs0⟩ := (isPreconnected_Ioo.intermediate_value hm ht hcont)
          (show (0 : ℝ) ∈ Icc _ _ from ⟨hn.le, h.le⟩)
        exact hnz s hs hs0
    refine ⟨_, _, bb_core hT hpq hsub hall hz0 hd0 hzb hdb ht0 htb, fun i => ?_, fun i => ?_⟩
    · simp
    · simp [hq]
  · have hall : ∀ t ∈ Ioo p q, cr (conjS (ζ t)).1 (conjS (ζ t)).2.2.1 < 0 := by
      intro t ht
      rw [cr_conjS]
      rcases lt_or_gt_of_ne (hnz t ht) with h | h
      · exfalso
        obtain ⟨s, hs, hs0⟩ := (isPreconnected_Ioo.intermediate_value ht hm hcont)
          (show (0 : ℝ) ∈ Icc _ _ from ⟨h.le, hpos.le⟩)
        exact hnz s hs hs0
      · linarith
    have hT' : Traj x y I (fun t => conjS (ζ t)) := hT.conj
    refine ⟨_, _, bb_core hT' hpq hsub hall ?_ ?_ ?_ ?_ ?_ ?_, fun i => ?_, fun i => ?_⟩
    · rw [cr_conjS, hz0]; simp
    · rw [dt_conjS]; exact hd0
    · rw [cr_conjS, hzb]; simp
    · rw [dt_conjS]; exact hdb
    · intro h; apply ht0
      simp only [conjS, br_cr_star] at h
      linarith
    · intro h; apply htb
      simp only [conjS, br_cr_star] at h
      linarith
    · simp [r_conjS, rdot_conjS]
    · simp [hq, r_conjS, rdot_conjS]

theorem Realizes.bb_pair {a c ε : ℝ} (ha : 0 < a) (hc : 0 < c) (hε : 0 < ε)
    {o : Orbit (dominantMass a c ε)} (hR : Realizes o (fun _ : Fin 3 => (1 : Body))) :
    ∃ (t1 t2 t3 : ℝ) (ζ₁ ζ₂ : ℝ → HS) (I₁ I₂ : Set ℝ),
      BB (ε * a) (ε * c) I₁ ζ₁ (t2 - t1) ∧ BB (ε * a) (ε * c) I₂ ζ₂ (t3 - t2) ∧
      (∀ i, r i (ζ₁ (t2 - t1)) = r i (relS o t2) ∧ rdot i (ζ₁ (t2 - t1)) = rdot i (relS o t2)) ∧
      (∀ i, r i (ζ₂ 0) = r i (relS o t2) ∧ rdot i (ζ₂ 0) = rdot i (relS o t2)) := by
  obtain ⟨lo, hi, hlohi, hsub, -, -, times, hmono, hin, hzero, hmid, hder⟩ := hR
  have hT := Orbit.toTraj ha hc hε o
  have hmem : ∀ i, times i ∈ o.domain := fun i =>
    hsub ⟨(hin i).1.le, (hin i).2.le⟩
  have h01 : times 0 < times 1 := hmono (by decide)
  have h12 : times 1 < times 2 := hmono (by decide)
  have hZ : ∀ i, cr (relS o (times i)).1 (relS o (times i)).2.2.1 = 0 := by
    intro i
    have h := (hzero (times i) ⟨(hin i).1.le, (hin i).2.le⟩).2 ⟨i, rfl⟩
    rw [area_eq_neg_cr] at h
    have : cr (o.q (times i) 0 - o.q (times i) 1) (o.q (times i) 2 - o.q (times i) 1) = 0 := by
      linarith
    exact this
  have hD : ∀ i, dt (relS o (times i)).1 (relS o (times i)).2.2.1 < 0 := fun i =>
    sh_middle_one_dt_neg _ (o.noCollision _ (hmem i)) (hmid i)
  have hTr : ∀ i, cr (relS o (times i)).2.1 (relS o (times i)).2.2.1 +
      cr (relS o (times i)).1 (relS o (times i)).2.2.2 ≠ 0 := by
    intro i hT0
    obtain ⟨d, hd, hdd⟩ := hder i
    have h1 := (hasDerivAt_crUU hT (hmem i)).neg
    have h2 : (fun t => area (o.q t)) = fun τ => -cr (relS o τ).1 (relS o τ).2.2.1 := by
      funext t; exact area_eq_neg_cr _
    rw [h2] at hdd
    have := hdd.unique h1
    apply hd
    rw [this, hT0]; simp
  have hnz : ∀ j k : Fin 3, (∀ i, times i ≤ times j ∨ times k ≤ times i) →
      ∀ t ∈ Ioo (times j) (times k), cr (relS o t).1 (relS o t).2.2.1 ≠ 0 := by
    intro j k hjk t ht h0
    have htm : t ∈ Icc lo hi := ⟨by linarith [(hin j).1, ht.1], by linarith [(hin k).2, ht.2]⟩
    have h1 : area (o.q t) = 0 := by
      have : cr (relS o t).1 (relS o t).2.2.1 = 0 := h0
      rw [area_eq_neg_cr]
      show -cr (relS o t).1 (relS o t).2.2.1 = 0
      rw [this]; simp
    obtain ⟨i, hi'⟩ := (hzero t htm).1 h1
    rcases hjk i with h | h <;> linarith [ht.1, ht.2]
  have hI : ∀ j k : Fin 3, times j < times k → Icc (times j) (times k) ⊆ o.domain := fun j k _ t ht =>
    hsub ⟨by linarith [(hin j).1, ht.1], by linarith [(hin k).2, ht.2]⟩
  obtain ⟨I₁, ζ₁, hB1, e1, e1'⟩ := bb_of_traj hT h01 (hI 0 1 h01)
    (hnz 0 1 (by
      intro i; fin_cases i
      · exact Or.inl le_rfl
      · exact Or.inr le_rfl
      · exact Or.inr h12.le)) (hZ 0) (hD 0) (hZ 1) (hD 1) (hTr 0) (hTr 1)
  obtain ⟨I₂, ζ₂, hB2, e2, e2'⟩ := bb_of_traj hT h12 (hI 1 2 h12)
    (hnz 1 2 (by
      intro i; fin_cases i
      · exact Or.inl h01.le
      · exact Or.inl le_rfl
      · exact Or.inr le_rfl)) (hZ 1) (hD 1) (hZ 2) (hD 2) (hTr 1) (hTr 2)
  exact ⟨times 0, times 1, times 2, ζ₁, ζ₂, I₁, I₂, hB1, hB2, e1', e2⟩

theorem short_exclusion (a c ε : ℝ) (ha : 0 < a) (hc : 0 < c) (hε : 0 < ε)
    (hε0 : ε ≤ 1 / (100 * (a + c))) :
    ¬ WordRealizable (dominantMass a c ε) (fun _ : Fin 3 => (1 : Body)) := by
  rintro ⟨o, hR⟩
  obtain ⟨t1, t2, t3, ζ₁, ζ₂, I₁, I₂, hB1, hB2, e1, e2⟩ := Realizes.bb_pair ha hc hε hR
  have hx : 0 < ε * a := mul_pos hε ha
  have hy : 0 < ε * c := mul_pos hε hc
  have hm : ε * a + ε * c ≤ 1 / 100 := by
    have hac : 0 < 100 * (a + c) := by positivity
    rw [le_div_iff₀ hac] at hε0
    nlinarith
  obtain ⟨i, hi⟩ := exists_out (rads ζ₁) (rdots ζ₁) (t2 - t1)
  have hA1 : Act (rads ζ₁) i (t2 - t1) := sb_act_of_out hi
  have hA2 : Act (rads ζ₂) i 0 := by
    have h1 : r i (ζ₁ (t2 - t1)) ≤ r (!i) (ζ₁ (t2 - t1)) := hA1
    show r i (ζ₂ 0) ≤ r (!i) (ζ₂ 0)
    rw [(e2 i).1, (e2 (!i)).1]
    rw [(e1 i).1, (e1 (!i)).1] at h1
    exact h1
  have n1 := one_sided_end hx hy hm hB1 i hA1
  have n2 := one_sided hx hy hm hB2 i hA2
  rw [(e1 i).2] at n1
  rw [(e2 i).2] at n2
  linarith

end ACS4.Short
