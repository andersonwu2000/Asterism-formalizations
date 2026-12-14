import ACS4.ShortDefs
import ACS4.ShortTwoBranch
import ACS4.ShortRadial
import ACS4.ShortImpulse
import ACS4.ShortSpeed
import ACS4.ShortEscape
import ACS4.ShortAngle

/-!
# ShortOneSided: the one-sided theorem

Theorem 1.1 of the paper: on a BB interval the nearer body has
`ḋ(0+) > 0` (and, by time reversal, `ḋ(b-) < 0`).
-/

noncomputable section
namespace ACS4.Short
open Set Filter Topology

variable {x y : ℝ} {I : Set ℝ} {ζ : ℝ → HS}

/-- impulse → speed → (max V (3/2) = V) → escape_torque, contradicting `hW.PL` at an `Inc` label. -/
theorem window_false (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) {L : ℝ}
    (hW : Window x y I ζ L) : False := by
  obtain ⟨i0, hi0⟩ := exists_out (rads ζ) (rdots ζ) 0
  obtain ⟨hE, hZ⟩ := impulse hx hy hm hW hi0
  have hP := hW.Ppos 0 ⟨le_rfl, hW.L_pos⟩ i0 (sb_act_of_out hi0)
  have hh : 0 < h i0 (ζ 0) := by
    have hm0 : ∀ k, 0 ≤ mI x y k := fun k => by cases k <;> simp [hx.le, hy.le]
    have hmJ : ∀ k, 0 < mJ x y k := fun k => by cases k <;> simp [hx, hy]
    have hBf : 0 < Bf x y i0 (ζ 0) := by
      have := Real.neg_one_le_cos (Fz (mI x y i0) (theta x y i0 (ζ 0)))
      unfold Bf
      nlinarith [hm0 i0]
    unfold P at hP
    have hd : 0 < mJ x y i0 * Bf x y i0 (ζ 0) := mul_pos (hmJ i0) hBf
    have hn := (div_pos_iff_of_pos_right hd).1 hP
    have hs : 0 < mI x y i0 + mJ x y i0 := add_pos_of_nonneg_of_pos (hm0 i0) (hmJ i0)
    exact (mul_pos_iff_of_pos_left hs).1 hn
  have hspeed := speed hx hy hm hW hi0 hE hZ
  have hmax : max (h i0 (ζ 0)) (3 / 2) = h i0 (ζ 0) := by
    apply max_eq_left
    nlinarith
  rw [hmax] at hE
  have hesc := escape_torque hx hy hm hW hi0 hspeed hE hZ
  obtain ⟨j, hj⟩ := exists_inc (rads ζ) (rdots ζ) L
  have h1 := hesc j hj
  have h2 := hW.PL j hj
  linarith

theorem one_sided {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100)
    {I : Set ℝ} {ζ : ℝ → HS} {b : ℝ} (hB : BB x y I ζ b) :
    ∀ i, Act (rads ζ) i 0 → 0 < rdot i (ζ 0) := by
  intro i hi
  by_contra hneg
  rw [not_lt] at hneg
  obtain ⟨I', ζ', L', hW⟩ := window_of_radial hx hy hm hB (fun j hj => by
    rcases sb_bool j i with e | e
    · subst e; exact hneg
    · subst e
      have hi' : i = !(!i) := (Bool.not_not i).symm
      have hact : rads ζ i 0 ≤ rads ζ (!i) 0 := hi
      rcases hj with hj | ⟨hj1, hj2⟩
      · exact absurd hj (not_lt.2 (by simpa [Bool.not_not] using hact))
      · simp only [rdots] at hj2
        have : rdot (!i) (ζ 0) ≤ rdot (!!i) (ζ 0) := hj2
        simp only [Bool.not_not] at this
        exact this.trans hneg)
  exact window_false hx hy hm hW

/-- `one_sided` applied to `hB.reverse` (`rdot` flips sign under `revS`). -/
theorem one_sided_end (hx : 0 < x) (hy : 0 < y) (hm : x + y ≤ 1 / 100) {b : ℝ}
    (hB : BB x y I ζ b) : ∀ i, Act (rads ζ) i b → rdot i (ζ b) < 0 := by
  intro i hi
  have h := one_sided hx hy hm hB.reverse i (by
    simpa [Act, rads, r_revS] using hi)
  simpa [rdot_revS] using h

end ACS4.Short
