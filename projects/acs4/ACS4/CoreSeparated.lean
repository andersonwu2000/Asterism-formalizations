import ACS4.SeparatedGeneral
import ACS4.SeparatedOrbit
import ACS4.ConeOrbitGeneral

/-!
# The core separated wing

1. General reconstruction of Newtonian trajectories from a Levi-Civita solution whose initial
   state is arbitrary (admissible, `Z 0 ≠ 0`, satisfying the LC energy constraint
   `2‖W‖² - (a+b) = h‖Z‖²`), instead of a launch state.
2. The chart `lcChart` from the physical relative state to the LC state.
3. The core separated wing.
-/

noncomputable section
namespace ACS4
open Filter Topology

/-! ## 1. General reconstruction -/

/-- Common-clock equations for an LC solution with arbitrary initial state: only the constancy of
the parameters and the energy constraint at time `0` are used. -/
theorem lcG_clock_equations (ζ : ℝ → LCParameterState) (p : LCParameters) (T : ℝ → ℝ)
    {r s : ℝ} (hr : 0 ≤ r) (hs : s ∈ Set.Icc 0 r)
    (hζ : ∀ t ∈ Set.Icc 0 r, HasDerivAt ζ (lcAugmentedField (ζ t)) t)
    (hp0 : (ζ 0).1 = p)
    (hcon : 2*‖(ζ 0).2.2.1‖^2-(p.1+p.2.1) = (ζ 0).2.2.2.1*‖(ζ 0).2.1‖^2)
    (hne : (ζ s).2.1 ≠ 0)
    (hT : ∀ᶠ t in 𝓝 s, HasDerivAt T (‖(ζ t).2.1‖^2) t) :
    let Z := fun t => (ζ t).2.1
    let W := fun t => (ζ t).2.2.1
    let Y := fun t => (ζ t).2.2.2.2.1
    let P := fun t => (ζ t).2.2.2.2.2
    let F := p.2.2.2^2 • jacobiInnerPerturbation p.1 p.2.1 p.2.2.1
      (p.2.2.2 • Z s^2) (Y s)
    let G := p.2.2.2^3 • jacobiOuterAcceleration p.1 p.2.1 p.2.2.1
      (p.2.2.2 • Z s^2) (Y s)
    ∃ τ : ℝ → ℝ, τ (T s) = s ∧
      HasDerivAt τ (‖Z s‖^2)⁻¹ (T s) ∧
      (∀ᶠ t in 𝓝 s, τ (T t) = t) ∧
      (∀ᶠ t in 𝓝 (T s), T (τ t) = t) ∧
      HasDerivAt (fun t => Z (τ t)^2)
        ((‖Z s‖^2)⁻¹ • (2*Z s*W s)) (T s) ∧
      HasDerivAt (fun t => (‖Z (τ t)‖^2)⁻¹ • (2*Z (τ t)*W (τ t)))
        ((-(p.1+p.2.1)/‖Z s^2‖^3) • (Z s)^2+F) (T s) ∧
      HasDerivAt (fun t => Y (τ t)) (P s) (T s) ∧
      HasDerivAt (fun t => P (τ t)) G (T s) := by
  dsimp only
  have hp : (ζ s).1 = p := by
    rw [lc_augmented_parameters_constant ζ hζ s hs, hp0]
  apply lc_common_clock_equations (fun t => (ζ t).2.1) (fun t => (ζ t).2.2.1)
    (fun t => (ζ t).2.2.2.2.1) (fun t => (ζ t).2.2.2.2.2) T s
    (ζ s).2.2.2.1 (p.1+p.2.1) _ _ _ _ _ _ hne
    (lc_augmented_constraint_preserved ζ hr hζ hcon s hs) hT
  · exact (hζ s hs).snd.fst
  · have hd : HasDerivAt (fun t => (ζ t).2.2.1)
        (lcAugmentedField (ζ s)).2.2.1 s := (hζ s hs).snd.snd.fst
    simpa only [lcAugmentedField,lcParameterizedField,lcThreeBodyField,hp] using hd
  · exact (hζ s hs).snd.snd.snd.snd.fst
  · have hd : HasDerivAt (fun t => (ζ t).2.2.2.2.2)
        (lcAugmentedField (ζ s)).2.2.2.2.2 s := (hζ s hs).snd.snd.snd.snd.snd
    simpa only [lcAugmentedField,lcParameterizedField,lcThreeBodyField,hp,
      smul_smul,mul_comm] using hd

set_option maxHeartbeats 800000 in
theorem lcG_local_newton (ζ : ℝ → LCParameterState)
    (a b c σ κ : ℝ) {r s : ℝ}
    (hab : a+b ≠ 0) (hM : a+b+c ≠ 0)
    (hσ : 0 < σ) (hκ : κ ≠ 0) (hscale : κ^2 = σ^3)
    (hs : s ∈ Set.Ioo 0 r)
    (hζ : ∀ t ∈ Set.Icc 0 r, HasDerivAt ζ (lcAugmentedField (ζ t)) t)
    (hp0 : (ζ 0).1 = (a,b,c,σ))
    (hcon : 2*‖(ζ 0).2.2.1‖^2-(a+b) = (ζ 0).2.2.2.1*‖(ζ 0).2.1‖^2)
    (hne : (ζ s).2.1 ≠ 0) :
    let T := lcClock (fun t => (ζ t).2.1) 0
    ∃ τ : ℝ → ℝ, τ (T s) = s ∧
      HasDerivAt τ (‖(ζ s).2.1‖^2)⁻¹ (T s) ∧
      (∀ᶠ t in 𝓝 s, τ (T t) = t) ∧
      (∀ᶠ t in 𝓝 (T s), T (τ t) = t) ∧
      let q := fun t => jacobiPositions a b c
        (σ • (ζ (τ (t/κ))).2.1^2) (ζ (τ (t/κ))).2.2.2.2.1
      let v := fun t => jacobiPositions a b c
        ((σ/κ) • ((‖(ζ (τ (t/κ))).2.1‖^2)⁻¹ •
          (2*(ζ (τ (t/κ))).2.1*(ζ (τ (t/κ))).2.2.1)))
        (κ⁻¹ • (ζ (τ (t/κ))).2.2.2.2.2)
      ∀ i : Body, HasDerivAt (fun t => q t i) (v (κ*T s) i) (κ*T s) ∧
        HasDerivAt (fun t => v t i) (force (![a,b,c] : Mass) (q (κ*T s)) i) (κ*T s) := by
  dsimp only
  let T := lcClock (fun t => (ζ t).2.1) 0
  obtain ⟨τ,hτ,hdτ,hleft,hright,hX,hV,hY,hP⟩ :=
    lcG_clock_equations ζ (a,b,c,σ) T
      (le_of_lt (lt_trans hs.1 hs.2)) ⟨hs.1.le,hs.2.le⟩ hζ hp0 hcon hne
      (lc_actual_clock_derivative ζ hζ hs)
  refine ⟨τ,hτ,hdτ,hleft,hright,?_⟩
  dsimp only [T] at hτ hX hV hY hP
  apply scaled_jacobi_newton a b c σ κ
    (fun t => (ζ (τ t)).2.1^2)
    (fun t => (‖(ζ (τ t)).2.1‖^2)⁻¹ • (2*(ζ (τ t)).2.1*(ζ (τ t)).2.2.1))
    (fun t => (ζ (τ t)).2.2.2.2.1) (fun t => (ζ (τ t)).2.2.2.2.2)
    hab hM hσ hκ hscale
  · simpa only [hτ] using hX
  · simpa only [hτ] using hY
  · simpa only [hτ,newtonKernel,smul_smul,div_eq_mul_inv] using hV
  · simpa only [hτ] using hP

set_option maxHeartbeats 800000 in
theorem lcG_window_newton (ζ : ℝ → LCParameterState)
    (a b c σ κ : ℝ) {r : ℝ}
    (hab : a+b ≠ 0) (hM : a+b+c ≠ 0)
    (hσ : 0 < σ) (hκ : κ ≠ 0) (hscale : κ^2 = σ^3)
    (hr : 0 ≤ r)
    (hζ : ∀ t ∈ Set.Icc 0 r, HasDerivAt ζ (lcAugmentedField (ζ t)) t)
    (hp0 : (ζ 0).1 = (a,b,c,σ))
    (hcon : 2*‖(ζ 0).2.2.1‖^2-(a+b) = (ζ 0).2.2.2.1*‖(ζ 0).2.1‖^2)
    (hne : ∀ s ∈ Set.Ioo 0 r, (ζ s).2.1 ≠ 0) :
    let T := lcClock (fun t => (ζ t).2.1) 0
    let τ := lcWindowInverse T 0 r
    let q := lcPhysicalPositions ζ a b c σ κ τ
    let v := lcPhysicalVelocities ζ a b c σ κ τ
    ∀ s ∈ Set.Ioo 0 r, ∀ i : Body,
      HasDerivAt (fun t => q t i) (v (κ*T s) i) (κ*T s) ∧
      HasDerivAt (fun t => v t i) (force (![a,b,c] : Mass) (q (κ*T s)) i) (κ*T s) := by
  dsimp only
  intro s hs
  let T := lcClock (fun t => (ζ t).2.1) 0
  obtain ⟨τ,hτ,hdτ,hleft,hright,hnewton⟩ :=
    lcG_local_newton ζ a b c σ κ hab hM hσ hκ hscale hs hζ hp0 hcon (hne s hs)
  have hm := lc_actual_integral_clock_strictMono ζ hr hζ hne
  have he := lc_window_inverse_eventually_eq T τ hm hs hτ hdτ.continuousAt hright
  have ht : (κ*T s)/κ = T s := by field_simp
  have hc : Tendsto (fun t : ℝ => t/κ) (𝓝 (κ*T s)) (𝓝 (T s)) := by
    have hc' : ContinuousAt (fun t : ℝ => t/κ) (κ*T s) := by fun_prop
    change Tendsto _ _ (𝓝 ((κ*T s)/κ)) at hc'
    rw [ht] at hc'
    exact hc'
  have he' : ∀ᶠ t in 𝓝 (κ*T s), lcWindowInverse T 0 r (t/κ) = τ (t/κ) := hc he
  apply newton_equations_congr (![a,b,c] : Mass)
    (lcPhysicalPositions ζ a b c σ κ τ) (lcPhysicalVelocities ζ a b c σ κ τ)
    (lcPhysicalPositions ζ a b c σ κ (lcWindowInverse T 0 r))
    (lcPhysicalVelocities ζ a b c σ κ (lcWindowInverse T 0 r)) _ _ hnewton
  · filter_upwards [he'] with t ht
    simp only [lcPhysicalPositions,ht]
  · filter_upwards [he'] with t ht
    simp only [lcPhysicalVelocities,ht]

set_option maxHeartbeats 800000 in
/-- **General physical interval.** The physical positions and velocities reconstructed from an LC
solution with arbitrary initial state (parameters fixed, energy constraint at `0`) solve
Newton's equations on the open physical window. -/
theorem lcG_physical_interval (ζ : ℝ → LCParameterState)
    (a b c σ κ : ℝ) {r : ℝ}
    (hab : a+b ≠ 0) (hM : a+b+c ≠ 0)
    (hσ : 0 < σ) (hκ : 0 < κ) (hscale : κ^2 = σ^3)
    (hr : 0 ≤ r)
    (hζ : ∀ t ∈ Set.Icc 0 r, HasDerivAt ζ (lcAugmentedField (ζ t)) t)
    (hp0 : (ζ 0).1 = (a,b,c,σ))
    (hcon : 2*‖(ζ 0).2.2.1‖^2-(a+b) = (ζ 0).2.2.2.1*‖(ζ 0).2.1‖^2)
    (hne : ∀ s ∈ Set.Ioo 0 r, (ζ s).2.1 ≠ 0) :
    let T := lcClock (fun t => (ζ t).2.1) 0
    let τ := lcWindowInverse T 0 r
    let q := lcPhysicalPositions ζ a b c σ κ τ
    let v := lcPhysicalVelocities ζ a b c σ κ τ
    ∀ t ∈ Set.Ioo (κ*T 0) (κ*T r), ∀ i : Body,
      HasDerivAt (fun u => q u i) (v t i) t ∧
      HasDerivAt (fun u => v u i) (force (![a,b,c] : Mass) (q t) i) t := by
  dsimp only
  intro t ht
  let T := lcClock (fun t => (ζ t).2.1) 0
  have hcZ : ContinuousOn (fun t => (ζ t).2.1) (Set.Icc 0 r) := by
    intro s hs
    have hd : HasDerivAt (fun u => (ζ u).2.1) (ζ s).2.2.1 s := (hζ s hs).snd.fst
    exact hd.continuousAt.continuousWithinAt
  have hc := lc_integral_clock_continuousOn _ hr hcZ
  have hm := lc_actual_integral_clock_strictMono ζ hr hζ hne
  have hu : t/κ ∈ Set.Ioo (T 0) (T r) := by
    constructor
    · apply (lt_div_iff₀ hκ).mpr
      simpa only [mul_comm] using ht.1
    · apply (div_lt_iff₀ hκ).mpr
      simpa only [mul_comm] using ht.2
  obtain ⟨hs,he⟩ := (lc_window_inverse T hr hc hm).2 (t/κ) hu
  have ht' : κ*T (lcWindowInverse T 0 r (t/κ)) = t := by
    rw [he]
    field_simp
  have h := lcG_window_newton ζ a b c σ κ hab hM hσ hκ.ne' hscale hr hζ hp0 hcon hne
    (lcWindowInverse T 0 r (t/κ)) hs
  change ∀ i : Body, HasDerivAt
    (fun u => lcPhysicalPositions ζ a b c σ κ (lcWindowInverse T 0 r) u i)
    (lcPhysicalVelocities ζ a b c σ κ (lcWindowInverse T 0 r) t i) t ∧
    HasDerivAt (fun u => lcPhysicalVelocities ζ a b c σ κ (lcWindowInverse T 0 r) u i)
      (force (![a,b,c] : Mass) (lcPhysicalPositions ζ a b c σ κ (lcWindowInverse T 0 r) t) i) t
  change ∀ i : Body, HasDerivAt _ _ (κ*T (lcWindowInverse T 0 r (t/κ))) ∧
    HasDerivAt _ _ (κ*T (lcWindowInverse T 0 r (t/κ))) at h
  rw [ht'] at h
  exact h

/-- Collision-freeness of the reconstructed positions on the open window. -/
theorem lcG_collisionFree (ζ : ℝ → LCParameterState)
    (a b c σ κ : ℝ) {r : ℝ}
    (hr : 0 ≤ r) (hσ : σ ≠ 0) (hκ : 0 < κ)
    (hζ : ∀ s ∈ Set.Icc 0 r, HasDerivAt ζ (lcAugmentedField (ζ s)) s)
    (hp0 : (ζ 0).1 = (a,b,c,σ))
    (hne : ∀ s ∈ Set.Ioo 0 r, (ζ s).2.1 ≠ 0)
    (ha : ∀ s ∈ Set.Ioo 0 r, LCAdmissible (ζ s)) :
    let T := lcClock (fun s => (ζ s).2.1) 0
    ∀ t ∈ Set.Ioo (κ*T 0) (κ*T r),
      CollisionFree (lcPhysicalPositions ζ a b c σ κ (lcWindowInverse T 0 r) t) := by
  dsimp only
  intro t ht
  let τ := lcWindowInverse (lcClock (fun s => (ζ s).2.1) 0) 0 r
  have hs : τ (t/κ) ∈ Set.Ioo 0 r := lc_actual_physical_inverse_mem ζ hr hκ hζ hne ht
  have hp : (ζ (τ (t/κ))).1 = (a,b,c,σ) := by
    rw [lc_augmented_parameters_constant ζ hζ _ ⟨hs.1.le,hs.2.le⟩,hp0]
  rw [lcPhysicalPositions_eq_chart ζ a b c σ κ τ t hp]
  apply lcPositions_collisionFree _ (ha _ hs) _ (hne _ hs)
  rw [hp]
  exact hσ

set_option maxHeartbeats 800000 in
/-- Left-endpoint limits of the reconstruction: the positions tend to
`jacobiPositions a b c (σ • Z₀²) Y₀` and the velocities to the velocity formula at the initial
state. -/
theorem lcG_endpoint (ζ : ℝ → LCParameterState)
    (a b c σ κ : ℝ) {r : ℝ} (hr : 0 < r) (hκ : 0 < κ)
    (hζ : ∀ s ∈ Set.Icc 0 r, HasDerivAt ζ (lcAugmentedField (ζ s)) s)
    (hZ0 : (ζ 0).2.1 ≠ 0)
    (hne : ∀ s ∈ Set.Ioo 0 r, (ζ s).2.1 ≠ 0) :
    let T := lcClock (fun t => (ζ t).2.1) 0
    let τ := lcWindowInverse T 0 r
    let l := 𝓝[Set.Ioo (κ*T 0) (κ*T r)] (κ*T 0)
    Tendsto (lcPhysicalPositions ζ a b c σ κ τ) l
      (𝓝 (jacobiPositions a b c (σ • (ζ 0).2.1^2) (ζ 0).2.2.2.2.1)) ∧
    Tendsto (lcPhysicalVelocities ζ a b c σ κ τ) l
      (𝓝 (jacobiPositions a b c
        ((σ/κ) • ((‖(ζ 0).2.1‖^2)⁻¹ • (2*(ζ 0).2.1*(ζ 0).2.2.1)))
        (κ⁻¹ • (ζ 0).2.2.2.2.2))) := by
  dsimp only
  let T := lcClock (fun t => (ζ t).2.1) 0
  have hcZ : ContinuousOn (fun t => (ζ t).2.1) (Set.Icc 0 r) := by
    intro t ht
    have hd : HasDerivAt (fun u => (ζ u).2.1) (ζ t).2.2.1 t := (hζ t ht).snd.fst
    exact hd.continuousAt.continuousWithinAt
  have hc := lc_integral_clock_continuousOn _ hr.le hcZ
  have hm := lc_actual_integral_clock_strictMono ζ hr.le hζ hne
  have hinv := lc_window_inverse_scaled_tendsto_left T hr hκ hc hm
  have hstate := (hζ 0 ⟨le_rfl,hr.le⟩).continuousAt.tendsto.comp hinv
  exact lcPhysical_tendsto ζ a b c σ κ (lcWindowInverse T 0 r) (ζ 0) hZ0 hstate

/-- `LCFirstEvent.collinearity` for an arbitrary nonvanishing initial inner coordinate. -/
theorem LCFirstEvent.collinearity' {ζ : ℝ → LCParameterState} {l r P : ℝ}
    (h : LCFirstEvent ζ l r P) (hl : 0 ≤ l) (hZ0 : (ζ 0).2.1 ≠ 0) :
    (∀ t ∈ Set.Icc 0 r, (ζ t).2.1 ≠ 0) ∧
    ∃ te ∈ Set.Ioo l r, lcAlignedImagCoordinate (ζ te) = 0 ∧
      (star (ζ te).2.2.2.2.1*(ζ te).2.1^2).im = 0 ∧
      0 < (star (ζ te).2.2.2.2.1*(ζ te).2.1^2).re ∧
      HasDerivAt (fun s => lcAlignedImagCoordinate (ζ s))
        (lcAlignedImagRate (ζ te)) te ∧
      lcAlignedImagRate (ζ te) < 0 ∧
      ∀ s ∈ Set.Ioo 0 te, (star (ζ s).2.2.2.2.1*(ζ s).2.1^2).im ≠ 0 := by
  obtain ⟨hadm,hreal,te,hte,hzero,hd,hneg,hbefore⟩ := h
  have hne : ∀ t ∈ Set.Icc 0 r, (ζ t).2.1 ≠ 0 := by
    intro t ht hz
    rcases eq_or_lt_of_le ht.1 with h0 | hpos
    · subst h0
      exact hZ0 hz
    · have := hreal t ⟨hpos,ht.2⟩
      simp [hz,lcAlignedReal] at this
  have hter : te ∈ Set.Icc 0 r := ⟨hl.trans hte.1.le,hte.2.le⟩
  refine ⟨hne,te,hte,hzero,?_,?_,hd,hneg,?_⟩
  · rw [lc_aligned_collinearity_factorization _ _ (hadm te hter).2]
    change _*_*lcAlignedImagCoordinate (ζ te) = 0
    rw [hzero,mul_zero]
  · exact lc_aligned_zero_positive_ray _ _ (hadm te hter).2 (hne te hter) hzero
  · intro s hs
    have hsr : s ∈ Set.Icc 0 r := ⟨hs.1.le,(hs.2.trans hte.2).le⟩
    have hY := (hadm s hsr).2
    rw [lc_aligned_collinearity_factorization _ _ hY]
    have hD : 0 < ‖(ζ s).2.2.2.2.1‖+(ζ s).2.2.2.2.1.re :=
      add_pos_of_nonneg_of_pos (norm_nonneg _) hY
    have hR : lcAlignedReal (ζ s).2.1 (ζ s).2.2.2.2.1 ≠ 0 := by
      intro h0
      have := hreal s ⟨hs.1,(hs.2.trans hte.2).le⟩
      rw [h0,zero_div] at this
      exact lt_irrefl 0 this
    have hI : lcAlignedImag (ζ s).2.1 (ζ s).2.2.2.2.1 ≠ 0 :=
      ne_of_gt (hbefore s ⟨hs.1.le,hs.2⟩)
    exact mul_ne_zero (mul_ne_zero hD.ne' hR) hI

set_option maxHeartbeats 1600000 in
/-- **Next syzygy of a Newtonian trajectory from an LC first event with general initial state.**
Let an LC solution `ζ` on `[0,r]` have fixed parameters `(a',b',c',σ)`, satisfy the LC energy
constraint at `0`, have `Z 0 ≠ 0`, and have the first event `LCFirstEvent ζ l r J`.  Every
Newtonian trajectory `q` whose data at `t₀` are the physical reconstruction of `ζ 0` has next
syzygy that is not a body-1-middle syzygy. -/
theorem lcG_next_syzygy_not_middle {a' b' c' σ l r J : ℝ} (hσ : 0 < σ)
    (hα : 0 ≤ a'/(a'+b')) (hab : a'+b' ≠ 0) (hM : a'+b'+c' ≠ 0) (hl : 0 < l) (hlr : l < r)
    (ζ : ℝ → LCParameterState)
    (hζ : ∀ t ∈ Set.Icc 0 r, HasDerivAt ζ (lcAugmentedField (ζ t)) t)
    (hp0 : (ζ 0).1 = (a',b',c',σ))
    (hcon : 2*‖(ζ 0).2.2.1‖^2-(a'+b') = (ζ 0).2.2.2.1*‖(ζ 0).2.1‖^2)
    (hZ0 : (ζ 0).2.1 ≠ 0) (hFE : LCFirstEvent ζ l r J)
    (q v : ℝ → State) (t₀ t₂ : ℝ) (ht₀₂ : t₀ < t₂)
    (hnewton : ∀ t ∈ Set.Icc t₀ t₂, ∀ i : Body,
      HasDerivAt (fun s => q s i) (v t i) t ∧
      HasDerivAt (fun s => v s i) (force (![a',b',c'] : Mass) (q t) i) t)
    (hcf : ∀ t ∈ Set.Icc t₀ t₂, CollisionFree (q t))
    (hq0 : q t₀ = jacobiPositions a' b' c' (σ • (ζ 0).2.1^2) (ζ 0).2.2.2.2.1)
    (hv0 : v t₀ = jacobiPositions a' b' c'
        ((σ/(σ*Real.sqrt σ)) • ((‖(ζ 0).2.1‖^2)⁻¹ • (2*(ζ 0).2.1*(ζ 0).2.2.1)))
        ((σ*Real.sqrt σ)⁻¹ • (ζ 0).2.2.2.2.2))
    (harea : ∀ t ∈ Set.Ioo t₀ t₂, area (q t) ≠ 0) (hzero : area (q t₂) = 0) :
    ¬ Middle (q t₂) 1 := by
  have hr : 0 < r := hl.trans hlr
  set κ : ℝ := σ*Real.sqrt σ with hκdef
  have hκ : 0 < κ := mul_pos hσ (Real.sqrt_pos.mpr hσ)
  have hscale : κ^2 = σ^3 := by
    rw [hκdef,mul_pow,Real.sq_sqrt hσ.le]
    ring
  have hadm := hFE.1
  obtain ⟨hne,te,hte,hzeroI,-,-,-,-,hbefore⟩ := hFE.collinearity' hl.le hZ0
  have hpar : ∀ t ∈ Set.Icc 0 r, (ζ t).1 = (a',b',c',σ) := fun t ht => by
    rw [lc_augmented_parameters_constant ζ hζ t ht,hp0]
  -- the regularized clock and its inverse
  set T := lcClock (fun t => (ζ t).2.1) 0 with hTdef
  have hneIoo : ∀ t ∈ Set.Ioo 0 r, (ζ t).2.1 ≠ 0 := fun t ht =>
    hne t (Set.Ioo_subset_Icc_self ht)
  have hcZ : ContinuousOn (fun t => (ζ t).2.1) (Set.Icc 0 r) := by
    intro t ht
    have hd : HasDerivAt (fun u => (ζ u).2.1) (ζ t).2.2.1 t := (hζ t ht).snd.fst
    exact hd.continuousAt.continuousWithinAt
  have hTc : ContinuousOn T (Set.Icc 0 r) := lc_integral_clock_continuousOn _ hr.le hcZ
  have hTm : StrictMonoOn T (Set.Icc 0 r) := lc_actual_integral_clock_strictMono ζ hr.le hζ hneIoo
  have hT0 : T 0 = 0 := by simp [hTdef,lcClock]
  have hinv := lc_window_inverse T hr.le hTc hTm
  set τ := lcWindowInverse T 0 r with hτdef
  have hr0 : (0 : ℝ) ∈ Set.Icc 0 r := ⟨le_rfl,hr.le⟩
  have hrr : r ∈ Set.Icc 0 r := ⟨hr.le,le_rfl⟩
  have hTr : 0 < T r := by
    have h := hTm hr0 hrr hr
    rwa [hT0] at h
  set W : ℝ := κ*T r with hWdef
  have hW : 0 < W := mul_pos hκ hTr
  -- physical reconstruction on (0, W)
  have hphys : ∀ t ∈ Set.Ioo (κ*T 0) (κ*T r), ∀ i : Body,
      HasDerivAt (fun u => lcPhysicalPositions ζ a' b' c' σ κ τ u i)
        (lcPhysicalVelocities ζ a' b' c' σ κ τ t i) t ∧
      HasDerivAt (fun u => lcPhysicalVelocities ζ a' b' c' σ κ τ u i)
        (force (![a',b',c'] : Mass) (lcPhysicalPositions ζ a' b' c' σ κ τ t) i) t :=
    lcG_physical_interval ζ a' b' c' σ κ hab hM hσ hκ hscale hr.le hζ hp0 hcon hneIoo
  have hcoll : ∀ t ∈ Set.Ioo (κ*T 0) (κ*T r),
      CollisionFree (lcPhysicalPositions ζ a' b' c' σ κ τ t) :=
    lcG_collisionFree ζ a' b' c' σ κ hr.le hσ.ne' hκ hζ hp0 hneIoo
      (fun t ht => (hadm t (Set.Ioo_subset_Icc_self ht)).1)
  have hend : Tendsto (lcPhysicalPositions ζ a' b' c' σ κ τ)
        (𝓝[Set.Ioo (κ*T 0) (κ*T r)] (κ*T 0))
        (𝓝 (jacobiPositions a' b' c' (σ • (ζ 0).2.1^2) (ζ 0).2.2.2.2.1)) ∧
      Tendsto (lcPhysicalVelocities ζ a' b' c' σ κ τ) (𝓝[Set.Ioo (κ*T 0) (κ*T r)] (κ*T 0))
        (𝓝 (jacobiPositions a' b' c'
          ((σ/κ) • ((‖(ζ 0).2.1‖^2)⁻¹ • (2*(ζ 0).2.1*(ζ 0).2.2.1)))
          (κ⁻¹ • (ζ 0).2.2.2.2.2))) :=
    lcG_endpoint ζ a' b' c' σ κ hr hκ hζ hZ0 hneIoo
  rw [hT0,mul_zero] at hphys hcoll hend
  -- shifted trajectory
  let Q : ℝ → State := fun t => lcPhysicalPositions ζ a' b' c' σ κ τ (t-t₀)
  let V : ℝ → State := fun t => lcPhysicalVelocities ζ a' b' c' σ κ τ (t-t₀)
  have hshift : ∀ t ∈ Set.Ioo t₀ (t₀+W), t-t₀ ∈ Set.Ioo 0 W := fun t ht =>
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hQ : ∀ t ∈ Set.Ioo t₀ (t₀+W), ∀ i : Body,
      HasDerivAt (fun u => Q u i) (V t i) t ∧
      HasDerivAt (fun u => V u i) (force (![a',b',c'] : Mass) (Q t) i) t := by
    intro t ht i
    have h := hphys (t-t₀) (hshift t ht) i
    exact ⟨h.1.comp_sub_const t t₀,h.2.comp_sub_const t t₀⟩
  have hlimit : Tendsto (fun t => t-t₀) (𝓝[>] t₀) (𝓝[Set.Ioo 0 W] 0) := by
    apply tendsto_nhdsWithin_iff.2
    constructor
    · have hc : ContinuousAt (fun t : ℝ => t-t₀) t₀ := by fun_prop
      have h0 : t₀-t₀ = 0 := sub_self t₀
      have hc' := hc.tendsto
      rw [h0] at hc'
      exact hc'.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (show t₀ < t₀+W by linarith)] with t ht
      exact hshift t ht
  have hQlim : Tendsto Q (𝓝[>] t₀) (𝓝 (q t₀)) := by
    rw [hq0]
    exact hend.1.comp hlimit
  have hVlim : Tendsto V (𝓝[>] t₀) (𝓝 (v t₀)) := by
    rw [hv0]
    exact hend.2.comp hlimit
  -- uniqueness on (t₀, min t₂ (t₀+W))
  set bnd := min t₂ (t₀+W) with hbnd
  have hbnd0 : t₀ < bnd := lt_min ht₀₂ (by linarith)
  have hqq : ∀ t ∈ Set.Ioo t₀ bnd, Q t = q t ∧ V t = v t := by
    have ht₀ : t₀ ∈ Set.Icc t₀ t₂ := ⟨le_rfl,ht₀₂.le⟩
    have hc0 := continuousAt_of_newton (hnewton t₀ ht₀)
    apply newton_unique_of_right_limit (![a',b',c'] : Mass) q v Q V (q t₀) (v t₀) hbnd0
    · intro t ht
      exact hnewton t ⟨ht.1.le,ht.2.le.trans (min_le_left _ _)⟩
    · intro t ht
      exact hQ t ⟨ht.1,ht.2.trans_le (min_le_right _ _)⟩
    · intro t ht
      exact hcf t ⟨ht.1.le,ht.2.le.trans (min_le_left _ _)⟩
    · intro t ht
      exact hcoll (t-t₀) (hshift t ⟨ht.1,ht.2.trans_le (min_le_right _ _)⟩)
    · exact hc0.1.tendsto.mono_left nhdsWithin_le_nhds
    · exact hc0.2.tendsto.mono_left nhdsWithin_le_nhds
    · exact hQlim
    · exact hVlim
    · exact hcf t₀ ht₀
  -- reconstructed positions in chart form
  have hchart : ∀ u ∈ Set.Ioo 0 W,
      τ (u/κ) ∈ Set.Ioo 0 r ∧ T (τ (u/κ)) = u/κ ∧
      lcPhysicalPositions ζ a' b' c' σ κ τ u = lcPositions (ζ (τ (u/κ))) := by
    intro u hu
    have huκ : u/κ ∈ Set.Ioo (T 0) (T r) := by
      rw [hT0]
      constructor
      · exact div_pos hu.1 hκ
      · rw [div_lt_iff₀ hκ]
        have := hu.2
        rw [hWdef] at this
        linarith
    obtain ⟨hmem,hTτ⟩ := hinv.2 (u/κ) huκ
    refine ⟨hmem,hTτ,?_⟩
    exact lcPhysicalPositions_eq_chart ζ a' b' c' σ κ τ u (hpar _ (Set.Ioo_subset_Icc_self hmem))
  -- the event time and the open interval before it
  have hte0 : te ∈ Set.Ioo 0 r := ⟨hl.trans hte.1,hte.2⟩
  have hteI : te ∈ Set.Icc 0 r := Set.Ioo_subset_Icc_self hte0
  have hTte : 0 < T te ∧ T te < T r := by
    have h1 := hTm hr0 hteI hte0.1
    have h2 := hTm hteI hrr hte0.2
    rw [hT0] at h1
    exact ⟨h1,h2⟩
  set tₑ := t₀+κ*T te with htedef
  have hte_mem : tₑ-t₀ ∈ Set.Ioo 0 W := by
    constructor
    · simp only [htedef,add_sub_cancel_left]
      exact mul_pos hκ hTte.1
    · simp only [htedef,add_sub_cancel_left,hWdef]
      exact mul_lt_mul_of_pos_left hTte.2 hκ
  have hte_lt : tₑ < t₀+W := by linarith [hte_mem.2]
  have hte_gt : t₀ < tₑ := by linarith [hte_mem.1]
  have hQe : Q tₑ = lcPositions (ζ te) := by
    have h := hchart (tₑ-t₀) hte_mem
    have hτe : τ ((tₑ-t₀)/κ) = te := by
      have : (tₑ-t₀)/κ = T te := by
        simp only [htedef,add_sub_cancel_left]
        field_simp
      rw [this]
      exact hinv.1 te hte0
    change lcPhysicalPositions ζ a' b' c' σ κ τ (tₑ-t₀) = _
    rw [h.2.2,hτe]
  have hevent : area (Q tₑ) = 0 ∧ ¬ Middle (Q tₑ) 1 := by
    rw [hQe]
    have hpe := hpar te hteI
    apply lcPositions_aligned_event (ζ te) (hadm te hteI).1
    · rw [hpe]; exact hσ
    · rw [hpe]; exact hα
    · exact hne te hteI
    · exact (hadm te hteI).2
    · exact hzeroI
  have hbeforeArea : ∀ t ∈ Set.Ioo t₀ tₑ, area (Q t) ≠ 0 := by
    intro t ht
    have hu : t-t₀ ∈ Set.Ioo 0 W := ⟨by linarith [ht.1],by linarith [ht.2,hte_lt]⟩
    obtain ⟨hmem,hTτ,heq⟩ := hchart (t-t₀) hu
    change area (lcPhysicalPositions ζ a' b' c' σ κ τ (t-t₀)) ≠ 0
    rw [heq,lcPositions_area,hpar _ (Set.Ioo_subset_Icc_self hmem)]
    have hlt : τ ((t-t₀)/κ) < te := by
      by_contra hcon
      have hge := hTm.monotoneOn hteI (Set.Ioo_subset_Icc_self hmem) (le_of_not_gt hcon)
      rw [hTτ] at hge
      have : (t-t₀)/κ < T te := by
        rw [div_lt_iff₀ hκ]
        have := ht.2
        rw [htedef] at this
        linarith
      linarith
    exact mul_ne_zero hσ.ne' (hbefore _ ⟨hmem.1,hlt⟩)
  have hQcont : ∀ t ∈ Set.Ioo t₀ (t₀+W), ContinuousAt Q t := fun t ht =>
    (continuousAt_of_newton (hQ t ht)).1
  have ht₂I : t₂ ∈ Set.Icc t₀ t₂ := ⟨ht₀₂.le,le_rfl⟩
  have hqcont : ContinuousAt q t₂ := (continuousAt_of_newton (hnewton t₂ ht₂I)).1
  rcases lt_trichotomy tₑ t₂ with hlt | heq | hgt
  · exfalso
    have hin : tₑ ∈ Set.Ioo t₀ bnd := ⟨hte_gt,lt_min hlt hte_lt⟩
    have h := (hqq tₑ hin).1
    apply harea tₑ ⟨hte_gt,hlt⟩
    rw [← h]
    exact hevent.1
  · have hb : bnd = t₂ := min_eq_left (heq ▸ hte_lt.le)
    have hQq : Q t₂ = q t₂ := eq_at_right_endpoint ht₀₂
      (hQcont t₂ ⟨ht₀₂,heq ▸ hte_lt⟩) hqcont
      (fun t ht => (hqq t (hb ▸ ht)).1)
    rw [← hQq,← heq]
    exact hevent.2
  · exfalso
    have ht₂W : t₂ < t₀+W := hgt.trans hte_lt
    have hb : bnd = t₂ := min_eq_left ht₂W.le
    have hQq : Q t₂ = q t₂ := eq_at_right_endpoint ht₀₂
      (hQcont t₂ ⟨ht₀₂,ht₂W⟩) hqcont
      (fun t ht => (hqq t (hb ▸ ht)).1)
    apply hbeforeArea t₂ ⟨ht₀₂,hgt⟩
    rw [hQq]
    exact hzero

/-! ## 2. The chart from the physical relative state to the LC state -/

/-- The inner Levi-Civita coordinate: the square-root branch `Z = i √(-u/σ)` (principal branch,
so `Z² = u/σ` and `Z ≈ i` near `u = -σ`). -/
def lcChartZ (σ : ℝ) (u : ℂ) : ℂ := Complex.I * (((-σ⁻¹ : ℝ) • u) ^ (2⁻¹ : ℂ))

/-- The inner LC velocity `W = κ du conj Z / (2σ)` with `κ = σ√σ`. -/
def lcChartW (σ : ℝ) (u du : ℂ) : ℂ :=
  ((σ * Real.sqrt σ / (2*σ) : ℝ) : ℂ) * (du * starRingEnd ℂ (lcChartZ σ u))

/-- **The chart.**  Physical relative state `(u, du, v, dv)` (relative to body 1) and
parameters `p = (a,b,c,σ)` to the LC state `(Z, W, h, Y, P)` with `Z² σ = u`, `Y = v - α u`,
`P = κ (dv - α du)`, `α = a/(a+b)`, `κ = σ√σ`, and `h` determined by the LC constraint
`2‖W‖² - (a+b) = h‖Z‖²`. -/
def lcChart (p : LCParameters) (S : HState) : LCParameterState :=
  (p, (lcChartZ p.2.2.2 S.1, lcChartW p.2.2.2 S.1 S.2.1,
    (2*‖lcChartW p.2.2.2 S.1 S.2.1‖^2 - (p.1+p.2.1))/‖lcChartZ p.2.2.2 S.1‖^2,
    S.2.2.1 - (p.1/(p.1+p.2.1)) • S.1,
    (p.2.2.2 * Real.sqrt p.2.2.2) • (S.2.2.2 - (p.1/(p.1+p.2.1)) • S.2.1)))

theorem lcChart_fst (p : LCParameters) (S : HState) : (lcChart p S).1 = p := rfl

theorem lcChartZ_sq {σ : ℝ} (hσ : σ ≠ 0) (u : ℂ) : σ • (lcChartZ σ u)^2 = u := by
  have h : ((((-σ⁻¹ : ℝ) • u) ^ (2⁻¹ : ℂ)))^2 = (-σ⁻¹ : ℝ) • u :=
    Complex.cpow_ofNat_inv_pow _ 2
  unfold lcChartZ
  have hσC : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ
  rw [mul_pow, h, Complex.I_sq, Complex.real_smul, Complex.real_smul]
  push_cast
  field_simp

theorem lcChartZ_ne_zero {σ : ℝ} (hσ : σ ≠ 0) {u : ℂ} (hu : u ≠ 0) : lcChartZ σ u ≠ 0 := by
  intro h
  apply hu
  rw [← lcChartZ_sq hσ u, h]
  simp

theorem lcChartZ_normSq {σ : ℝ} (hσ : 0 < σ) (u : ℂ) : ‖lcChartZ σ u‖^2 = ‖u‖/σ := by
  have h := congrArg (fun z : ℂ => ‖z‖) (lcChartZ_sq hσ.ne' u)
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hσ, norm_pow] at h
  field_simp
  linarith

/-- The velocity recovered from the chart is the physical one. -/
theorem lcChart_velocity {σ : ℝ} (hσ : 0 < σ) {u : ℂ} (hu : u ≠ 0) (du : ℂ) :
    (σ/(σ * Real.sqrt σ)) • ((‖lcChartZ σ u‖^2)⁻¹ • (2 * lcChartZ σ u * lcChartW σ u du)) = du := by
  have hZ := lcChartZ_ne_zero hσ.ne' hu
  have hn : (‖lcChartZ σ u‖^2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hZ)
  have hs : 0 < Real.sqrt σ := Real.sqrt_pos.mpr hσ
  have hzz : lcChartZ σ u * starRingEnd ℂ (lcChartZ σ u) = ((‖lcChartZ σ u‖^2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  unfold lcChartW
  rw [Complex.real_smul, Complex.real_smul]
  have : 2 * lcChartZ σ u * (((σ * Real.sqrt σ / (2*σ) : ℝ) : ℂ) *
      (du * starRingEnd ℂ (lcChartZ σ u))) =
      2 * ((σ * Real.sqrt σ / (2*σ) : ℝ) : ℂ) * du *
        (lcChartZ σ u * starRingEnd ℂ (lcChartZ σ u)) := by ring
  rw [this, hzz]
  have hnC : ((‖lcChartZ σ u‖^2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn
  have hσC : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
  have hsC : (Real.sqrt σ : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hnR : (‖lcChartZ σ u‖ : ℂ) ≠ 0 := by
    have : ‖lcChartZ σ u‖ ≠ 0 := norm_ne_zero_iff.mpr hZ
    exact_mod_cast this
  push_cast
  field_simp

/-- The chart satisfies the LC energy constraint. -/
theorem lcChart_constraint (p : LCParameters) (S : HState) (hσ : 0 < p.2.2.2) (hu : S.1 ≠ 0) :
    2*‖(lcChart p S).2.2.1‖^2 - (p.1+p.2.1) =
      (lcChart p S).2.2.2.1*‖(lcChart p S).2.1‖^2 := by
  have hZ := lcChartZ_ne_zero hσ.ne' hu
  have hn : (‖lcChartZ p.2.2.2 S.1‖^2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hZ)
  change 2*‖lcChartW p.2.2.2 S.1 S.2.1‖^2 - (p.1+p.2.1) =
    (2*‖lcChartW p.2.2.2 S.1 S.2.1‖^2 - (p.1+p.2.1))/‖lcChartZ p.2.2.2 S.1‖^2 *
      ‖lcChartZ p.2.2.2 S.1‖^2
  field_simp

theorem lcChart_Z_ne_zero (p : LCParameters) (S : HState) (hσ : 0 < p.2.2.2) (hu : S.1 ≠ 0) :
    (lcChart p S).2.1 ≠ 0 := lcChartZ_ne_zero hσ.ne' hu

/-- Reconstruction identities of the chart: position, exterior coordinate, velocity and
exterior momentum are those of the physical state. -/
theorem lcChart_reconstruct (p : LCParameters) (S : HState) (hσ : 0 < p.2.2.2)
    (hu : S.1 ≠ 0) :
    p.2.2.2 • (lcChart p S).2.1^2 = S.1 ∧
    (lcChart p S).2.2.2.2.1 = S.2.2.1 - (p.1/(p.1+p.2.1)) • S.1 ∧
    (p.2.2.2/(p.2.2.2 * Real.sqrt p.2.2.2)) •
      ((‖(lcChart p S).2.1‖^2)⁻¹ • (2 * (lcChart p S).2.1 * (lcChart p S).2.2.1)) = S.2.1 ∧
    (p.2.2.2 * Real.sqrt p.2.2.2)⁻¹ • (lcChart p S).2.2.2.2.2 =
      S.2.2.2 - (p.1/(p.1+p.2.1)) • S.2.1 := by
  refine ⟨lcChartZ_sq hσ.ne' S.1, rfl, lcChart_velocity hσ hu S.2.1, ?_⟩
  have hs : 0 < Real.sqrt p.2.2.2 := Real.sqrt_pos.mpr hσ
  have hk : 0 < p.2.2.2 * Real.sqrt p.2.2.2 := mul_pos hσ hs
  change (p.2.2.2 * Real.sqrt p.2.2.2)⁻¹ • ((p.2.2.2 * Real.sqrt p.2.2.2) • _) = _
  rw [smul_smul, inv_mul_cancel₀ hk.ne', one_smul]

/-- Reflection equivariance of the chart (on `Re u < 0`). -/
theorem lcChart_reflect (p : LCParameters) (S : HState) (hσ : 0 < p.2.2.2)
    (hre : S.1.re < 0) :
    lcChart p (helioReflect S) = lcAugmentedReflect (lcChart p S) := by
  have hx : ((-p.2.2.2⁻¹ : ℝ) • S.1) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    left
    simp only [Complex.smul_re, smul_eq_mul]
    have : 0 < p.2.2.2⁻¹ := inv_pos.mpr hσ
    nlinarith
  have harg : ((-p.2.2.2⁻¹ : ℝ) • S.1).arg ≠ Real.pi :=
    (Complex.mem_slitPlane_iff_arg.mp hx).1
  have hsq : ((-p.2.2.2⁻¹ : ℝ) • starRingEnd ℂ S.1) ^ (2⁻¹ : ℂ) =
      starRingEnd ℂ (((-p.2.2.2⁻¹ : ℝ) • S.1) ^ (2⁻¹ : ℂ)) := by
    have h := Complex.conj_cpow ((-p.2.2.2⁻¹ : ℝ) • S.1) (2⁻¹ : ℂ) harg
    have e : starRingEnd ℂ ((-p.2.2.2⁻¹ : ℝ) • S.1) =
        (-p.2.2.2⁻¹ : ℝ) • starRingEnd ℂ S.1 := by
      simp [Complex.real_smul]
    have h2 : starRingEnd ℂ (2⁻¹ : ℂ) = 2⁻¹ := by
      rw [map_inv₀]
      congr 1
    rw [e, h2] at h
    exact h
  have hZ : lcChartZ p.2.2.2 (starRingEnd ℂ S.1) = -starRingEnd ℂ (lcChartZ p.2.2.2 S.1) := by
    unfold lcChartZ
    rw [hsq]
    simp
  have hW : lcChartW p.2.2.2 (starRingEnd ℂ S.1) (starRingEnd ℂ S.2.1) =
      -starRingEnd ℂ (lcChartW p.2.2.2 S.1 S.2.1) := by
    unfold lcChartW
    rw [hZ]
    simp only [map_neg, map_mul, Complex.conj_conj, Complex.conj_ofReal]
    ring
  simp only [lcChart, lcAugmentedReflect, lcReflect, helioReflect_apply, hZ, hW]
  ext <;> simp [Complex.real_smul]

/-- The chart as a function of parameters and state. -/
def lcChartJ (q : LCParameters × HState) : LCParameterState := lcChart q.1 q.2

open scoped ContDiff in
theorem contDiffAt_cpow_half {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (fun w : ℂ => w ^ (2⁻¹ : ℂ)) z := by
  have hd : DifferentiableOn ℂ (fun w : ℂ => w ^ (2⁻¹ : ℂ)) Complex.slitPlane :=
    fun w hw => ((Complex.hasStrictDerivAt_cpow_const hw).hasDerivAt.differentiableAt
      ).differentiableWithinAt
  have h := (hd.contDiffOn Complex.isOpen_slitPlane (n := ∞)).contDiffAt
    (Complex.isOpen_slitPlane.mem_nhds hz)
  exact h.restrict_scalars ℝ

open scoped ContDiff in
theorem contDiffAt_lcChartJ {q : LCParameters × HState} (hσ : 0 < q.1.2.2.2)
    (hab : q.1.1 + q.1.2.1 ≠ 0) (hre : q.2.1.re < 0) :
    ContDiffAt ℝ ∞ lcChartJ q := by
  have hσ0 : q.1.2.2.2 ≠ 0 := hσ.ne'
  have cσ : ContDiffAt ℝ ∞ (fun q : LCParameters × HState => q.1.2.2.2) q := by fun_prop
  have cu : ContDiffAt ℝ ∞ (fun q : LCParameters × HState => q.2.1) q := by fun_prop
  have cdu : ContDiffAt ℝ ∞ (fun q : LCParameters × HState => q.2.2.1) q := by fun_prop
  have cv : ContDiffAt ℝ ∞ (fun q : LCParameters × HState => q.2.2.2.1) q := by fun_prop
  have cdv : ContDiffAt ℝ ∞ (fun q : LCParameters × HState => q.2.2.2.2) q := by fun_prop
  have ca : ContDiffAt ℝ ∞ (fun q : LCParameters × HState => q.1.1) q := by fun_prop
  have cb : ContDiffAt ℝ ∞ (fun q : LCParameters × HState => q.1.2.1) q := by fun_prop
  have cp : ContDiffAt ℝ ∞ (fun q : LCParameters × HState => q.1) q := by fun_prop
  have cα : ContDiffAt ℝ ∞ (fun q : LCParameters × HState => q.1.1/(q.1.1+q.1.2.1)) q :=
    ca.div (ca.add cb) hab
  have cinv : ContDiffAt ℝ ∞ (fun q : LCParameters × HState => (-q.1.2.2.2⁻¹ : ℝ)) q :=
    (cσ.inv hσ0).neg
  have cx : ContDiffAt ℝ ∞ (fun q : LCParameters × HState => (-q.1.2.2.2⁻¹ : ℝ) • q.2.1) q :=
    cinv.smul cu
  have hx : ((-q.1.2.2.2⁻¹ : ℝ) • q.2.1) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    left
    simp only [Complex.smul_re, smul_eq_mul]
    have : 0 < q.1.2.2.2⁻¹ := inv_pos.mpr hσ
    nlinarith
  have cs : ContDiffAt ℝ ∞ (fun q : LCParameters × HState =>
      ((-q.1.2.2.2⁻¹ : ℝ) • q.2.1) ^ (2⁻¹ : ℂ)) q :=
    ContDiffAt.comp (g := fun w : ℂ => w ^ (2⁻¹ : ℂ)) q (contDiffAt_cpow_half hx) cx
  have cZ : ContDiffAt ℝ ∞ (fun q : LCParameters × HState => lcChartZ q.1.2.2.2 q.2.1) q :=
    contDiffAt_const.mul cs
  have hZ0 : lcChartZ q.1.2.2.2 q.2.1 ≠ 0 :=
    lcChartZ_ne_zero hσ0 (fun h => by rw [h] at hre; simp at hre)
  have cconj : ContDiffAt ℝ ∞ (fun q : LCParameters × HState =>
      starRingEnd ℂ (lcChartZ q.1.2.2.2 q.2.1)) q :=
    (Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt).comp q cZ
  have csq : ContDiffAt ℝ ∞ (fun q : LCParameters × HState => Real.sqrt q.1.2.2.2) q :=
    cσ.sqrt hσ0
  have cc : ContDiffAt ℝ ∞ (fun q : LCParameters × HState =>
      (q.1.2.2.2 * Real.sqrt q.1.2.2.2 / (2*q.1.2.2.2) : ℝ)) q :=
    (cσ.mul csq).div (contDiffAt_const.mul cσ) (by positivity)
  have cW : ContDiffAt ℝ ∞ (fun q : LCParameters × HState =>
      lcChartW q.1.2.2.2 q.2.1 q.2.2.1) q :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp q cc).mul (cdu.mul cconj)
  have cnW : ContDiffAt ℝ ∞ (fun q : LCParameters × HState =>
      ‖lcChartW q.1.2.2.2 q.2.1 q.2.2.1‖^2) q := cW.norm_sq ℂ
  have cnZ : ContDiffAt ℝ ∞ (fun q : LCParameters × HState =>
      ‖lcChartZ q.1.2.2.2 q.2.1‖^2) q := cZ.norm_sq ℂ
  have hnZ : ‖lcChartZ q.1.2.2.2 q.2.1‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hZ0)
  have ch : ContDiffAt ℝ ∞ (fun q : LCParameters × HState =>
      (2*‖lcChartW q.1.2.2.2 q.2.1 q.2.2.1‖^2 - (q.1.1+q.1.2.1))/
        ‖lcChartZ q.1.2.2.2 q.2.1‖^2) q :=
    ((contDiffAt_const.mul cnW).sub (ca.add cb)).div cnZ hnZ
  have cY : ContDiffAt ℝ ∞ (fun q : LCParameters × HState =>
      q.2.2.2.1 - (q.1.1/(q.1.1+q.1.2.1)) • q.2.1) q := cv.sub (cα.smul cu)
  have cP : ContDiffAt ℝ ∞ (fun q : LCParameters × HState =>
      (q.1.2.2.2 * Real.sqrt q.1.2.2.2) • (q.2.2.2.2 - (q.1.1/(q.1.1+q.1.2.1)) • q.2.2.1)) q :=
    (cσ.mul csq).smul (cdv.sub (cα.smul cdu))
  exact cp.prodMk (cZ.prodMk (cW.prodMk (ch.prodMk (cY.prodMk cP))))

open scoped ContDiff in
/-- Uniform strict differentiability of the chart at a reference state, along the family of
parameters `(εa, 1, εc, σ)`, `ε → 0`; and continuity of the chart there. -/
theorem lcChart_family (a c σ : ℝ) (hσ : 0 < σ) (S₀ : HState) (hre : S₀.1.re < 0) :
    ∃ D : HState →L[ℝ] LCParameterState,
      (∀ w : HState, HasDerivAt (fun t : ℝ => lcChart (0,1,0,σ) (S₀ + t • w)) (D w) 0) ∧
      (∀ η > (0:ℝ), ∃ δ > (0:ℝ), ∀ ε : ℝ, |ε| < δ → ∀ S S' : HState,
        dist S S₀ < δ → dist S' S₀ < δ →
        ‖(lcChart (ε*a,1,ε*c,σ) S - lcChart (ε*a,1,ε*c,σ) S') - D (S - S')‖ ≤ η * ‖S - S'‖) ∧
      (∀ η > (0:ℝ), ∃ δ > (0:ℝ), ∀ ε : ℝ, |ε| < δ → ∀ S : HState, dist S S₀ < δ →
        dist (lcChart (ε*a,1,ε*c,σ) S) (lcChart (0,1,0,σ) S₀) < η) := by
  let Φ : ℝ × HState → LCParameterState := fun x => lcChart (x.1*a,1,x.1*c,σ) x.2
  have hΦ : ContDiffAt ℝ ∞ Φ (0,S₀) := by
    have h := contDiffAt_lcChartJ (q := ((0*a,1,0*c,σ),S₀)) (by simpa using hσ)
      (by simp) (by simpa using hre)
    have hm : ContDiffAt ℝ ∞ (fun x : ℝ × HState => ((x.1*a,(1:ℝ),x.1*c,σ),x.2)) (0,S₀) := by
      fun_prop
    exact ContDiffAt.comp (g := lcChartJ) (f := fun x : ℝ × HState =>
      ((x.1*a,(1:ℝ),x.1*c,σ),x.2)) (0,S₀) (by simpa using h) hm
  have hstrict : HasStrictFDerivAt Φ (fderiv ℝ Φ (0,S₀)) (0,S₀) :=
    (hΦ.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).hasStrictFDerivAt_fderiv one_ne_zero
  refine ⟨(fderiv ℝ Φ (0,S₀)).comp (ContinuousLinearMap.inr ℝ ℝ HState), ?_, ?_, ?_⟩
  · intro w
    have hf : HasDerivAt (fun t : ℝ => ((0:ℝ), S₀ + t • w)) ((0:ℝ), w) 0 := by
      refine (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk ?_
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add S₀
    have hl : HasFDerivAt Φ (fderiv ℝ Φ (0,S₀)) ((fun t : ℝ => ((0:ℝ), S₀ + t • w)) 0) := by
      simpa using hstrict.hasFDerivAt
    have := hl.comp_hasDerivAt (0:ℝ) hf
    convert this using 1
    · funext t
      simp [Φ]
    · simp
  · intro η hη
    have hev := hstrict.isLittleO.def hη
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨δ, hδ, fun ε hε S S' hS hS' => ?_⟩
    have hd : dist (((ε, S), (ε, S')) : (ℝ × HState) × (ℝ × HState)) ((0,S₀),(0,S₀)) < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      constructor
      · rw [Prod.dist_eq, max_lt_iff]
        exact ⟨by simpa [Real.dist_eq] using hε, hS⟩
      · rw [Prod.dist_eq, max_lt_iff]
        exact ⟨by simpa [Real.dist_eq] using hε, hS'⟩
    have h := hball hd
    have e : (((ε, S) : ℝ × HState) - (ε, S')) = (0, S - S') := by simp
    simp only [Φ] at h
    rw [e] at h
    simpa [Prod.norm_def] using h
  · intro η hη
    have hc := hΦ.continuousAt
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hc η hη
    refine ⟨δ, hδ, fun ε hε S hS => ?_⟩
    have hd : dist ((ε, S) : ℝ × HState) (0,S₀) < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [Real.dist_eq] using hε, hS⟩
    have h := hball hd
    simpa [Φ] using h

theorem complex_inner_I_ofReal (r : ℝ) : inner ℝ Complex.I (r : ℂ) = 0 := by
  simp [Complex.inner]

theorem complex_inner_negIreal_ofReal (s r : ℝ) :
    inner ℝ (-((s : ℂ) * Complex.I)) (r : ℂ) = 0 := by
  simp [Complex.inner]

/-- The derivative of the chart at the radial reference, in an imaginary direction. -/
theorem lcChart_deriv_ref {σ U y V : ℝ} (hσ : 0 < σ) (μu μdu μv μdv : ℝ) :
    HasDerivAt (fun t : ℝ => lcChart (0,1,0,σ)
        ((-(σ:ℂ), (U:ℂ), (y:ℂ), (V:ℂ)) +
          t • (((μu:ℂ)*Complex.I), ((μdu:ℂ)*Complex.I), ((μv:ℂ)*Complex.I),
            ((μdv:ℂ)*Complex.I))))
      ((0:LCParameters), (((μu/(2*σ) : ℝ) : ℂ),
        (((σ*Real.sqrt σ/(2*σ)) * (μdu + U*(μu/(2*σ))) : ℝ) : ℂ), (0:ℝ),
        ((μv:ℝ):ℂ)*Complex.I, (((σ*Real.sqrt σ) * μdv : ℝ) : ℂ)*Complex.I)) 0 := by
  have hσ0 : σ ≠ 0 := hσ.ne'
  have hσC : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ0
  have hu : HasDerivAt (fun t : ℝ => -(σ:ℂ) + t • ((μu:ℂ)*Complex.I)) ((μu:ℂ)*Complex.I) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const ((μu:ℂ)*Complex.I)).const_add (-(σ:ℂ))
  have hdu : HasDerivAt (fun t : ℝ => (U:ℂ) + t • ((μdu:ℂ)*Complex.I)) ((μdu:ℂ)*Complex.I) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const ((μdu:ℂ)*Complex.I)).const_add (U:ℂ)
  have hv : HasDerivAt (fun t : ℝ => (y:ℂ) + t • ((μv:ℂ)*Complex.I)) ((μv:ℂ)*Complex.I) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const ((μv:ℂ)*Complex.I)).const_add (y:ℂ)
  have hdv : HasDerivAt (fun t : ℝ => (V:ℂ) + t • ((μdv:ℂ)*Complex.I)) ((μdv:ℂ)*Complex.I) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const ((μdv:ℂ)*Complex.I)).const_add (V:ℂ)
  -- the inner square root
  have hx : HasDerivAt (fun t : ℝ => (-σ⁻¹ : ℝ) • (-(σ:ℂ) + t • ((μu:ℂ)*Complex.I)))
      ((-σ⁻¹ : ℝ) • ((μu:ℂ)*Complex.I)) 0 := hu.const_smul (-σ⁻¹ : ℝ)
  have hx0 : (-σ⁻¹ : ℝ) • (-(σ:ℂ) + (0:ℝ) • ((μu:ℂ)*Complex.I)) = 1 := by
    simp [Complex.real_smul]
    field_simp
  have hslit : (-σ⁻¹ : ℝ) • (-(σ:ℂ) + (0:ℝ) • ((μu:ℂ)*Complex.I)) ∈ Complex.slitPlane := by
    rw [hx0]; exact Complex.one_mem_slitPlane
  have hc := ((Complex.hasStrictDerivAt_cpow_const (c := (2⁻¹ : ℂ)) hslit).hasDerivAt).scomp
    (0:ℝ) hx
  have hZ : HasDerivAt (fun t : ℝ => lcChartZ σ (-(σ:ℂ) + t • ((μu:ℂ)*Complex.I)))
      (((μu/(2*σ) : ℝ) : ℂ)) 0 := by
    have h1 := hc.const_mul Complex.I
    unfold lcChartZ
    refine h1.congr_deriv ?_
    rw [hx0]
    simp only [Complex.one_cpow, mul_one, Complex.real_smul, smul_eq_mul]
    push_cast
    linear_combination (-(σ:ℂ)⁻¹ * μu * 2⁻¹) * Complex.I_sq
  have hZ0 : lcChartZ σ (-(σ:ℂ) + (0:ℝ) • ((μu:ℂ)*Complex.I)) = Complex.I := by
    unfold lcChartZ
    rw [hx0]
    simp
  -- W
  have hcj := hZ.star
  have hW : HasDerivAt (fun t : ℝ => lcChartW σ (-(σ:ℂ) + t • ((μu:ℂ)*Complex.I))
        ((U:ℂ) + t • ((μdu:ℂ)*Complex.I)))
      (((σ*Real.sqrt σ/(2*σ)) * (μdu + U*(μu/(2*σ))) : ℝ) : ℂ) 0 := by
    have h1 := (hdu.mul (hcj)).const_mul (((σ * Real.sqrt σ / (2*σ) : ℝ) : ℂ))
    unfold lcChartW
    refine h1.congr_deriv ?_
    rw [hZ0]
    simp only [zero_smul, add_zero, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    linear_combination (-((σ:ℂ) * (Real.sqrt σ:ℂ) / (2*σ)) * μdu) * Complex.I_sq
  have hW0 : lcChartW σ (-(σ:ℂ) + (0:ℝ) • ((μu:ℂ)*Complex.I))
      ((U:ℂ) + (0:ℝ) • ((μdu:ℂ)*Complex.I)) =
      -(((σ * Real.sqrt σ / (2*σ) * U : ℝ) : ℂ) * Complex.I) := by
    unfold lcChartW
    rw [hZ0]
    simp only [zero_smul, add_zero, Complex.conj_I]
    push_cast
    ring
  -- h
  have hnZ : HasDerivAt (fun t : ℝ => ‖lcChartZ σ (-(σ:ℂ) + t • ((μu:ℂ)*Complex.I))‖^2)
      0 0 := by
    have := hZ.norm_sq
    refine this.congr_deriv ?_
    rw [hZ0, complex_inner_I_ofReal]
    simp
  have hnW : HasDerivAt (fun t : ℝ => ‖lcChartW σ (-(σ:ℂ) + t • ((μu:ℂ)*Complex.I))
        ((U:ℂ) + t • ((μdu:ℂ)*Complex.I))‖^2) 0 0 := by
    have := hW.norm_sq
    refine this.congr_deriv ?_
    rw [hW0, complex_inner_negIreal_ofReal]
    simp
  have hZ1 : ‖lcChartZ σ (-(σ:ℂ) + (0:ℝ) • ((μu:ℂ)*Complex.I))‖^2 = 1 := by
    rw [hZ0]; simp
  have hh : HasDerivAt (fun t : ℝ =>
      (2*‖lcChartW σ (-(σ:ℂ) + t • ((μu:ℂ)*Complex.I)) ((U:ℂ) + t • ((μdu:ℂ)*Complex.I))‖^2
        - ((0:ℝ)+1))/‖lcChartZ σ (-(σ:ℂ) + t • ((μu:ℂ)*Complex.I))‖^2) 0 0 := by
    have h1 := (((hnW.const_mul 2).sub_const ((0:ℝ)+1)).div hnZ (by rw [hZ1]; norm_num))
    refine h1.congr_deriv ?_
    simp
  -- Y and P
  have hα : (0:ℝ)/(0+1) = 0 := by norm_num
  have hY : HasDerivAt (fun t : ℝ => ((y:ℂ) + t • ((μv:ℂ)*Complex.I)) -
      ((0:ℝ)/(0+1)) • (-(σ:ℂ) + t • ((μu:ℂ)*Complex.I))) (((μv:ℝ):ℂ) * Complex.I) 0 := by
    simpa [hα] using hv
  have hP : HasDerivAt (fun t : ℝ => (σ * Real.sqrt σ) •
      (((V:ℂ) + t • ((μdv:ℂ)*Complex.I)) -
        ((0:ℝ)/(0+1)) • ((U:ℂ) + t • ((μdu:ℂ)*Complex.I))))
      ((((σ*Real.sqrt σ) * μdv : ℝ) : ℂ)*Complex.I) 0 := by
    have h1 := hdv.const_smul (σ * Real.sqrt σ)
    have hfun : (fun t : ℝ => (σ * Real.sqrt σ) •
        (((V:ℂ) + t • ((μdv:ℂ)*Complex.I)) -
          ((0:ℝ)/(0+1)) • ((U:ℂ) + t • ((μdu:ℂ)*Complex.I)))) =
        (σ * Real.sqrt σ) • fun t : ℝ => (V:ℂ) + t • ((μdv:ℂ)*Complex.I) := by
      funext t
      simp
    rw [hfun]
    refine h1.congr_deriv ?_
    simp [Complex.real_smul]
    ring
  have hall := (hasDerivAt_const (0:ℝ) ((0:ℝ),(1:ℝ),(0:ℝ),σ)).prodMk
    (hZ.prodMk (hW.prodMk (hh.prodMk (hY.prodMk hP))))
  simpa [lcChart] using hall

/-! ## 3. The core separated wing -/

/-- The inner reference variation of the parabolic case: `d t = d₀ + e₀ t`, `e t = e₀`. -/
theorem sepInner_parabolic_linear (d₀ e₀ : ℝ) :
    SepInner 0 (fun t : ℝ => d₀ + e₀ * t) (fun _ => e₀) where
  d1 t := by
    simpa using ((hasDerivAt_id t).const_mul e₀).const_add d₀
  d2 t := by simpa using hasDerivAt_const t e₀

set_option maxHeartbeats 1600000 in
/-- **Radial first event with a general transverse variation** (parabolic inner and exterior
radial references, body A colliding first).  The reference state is the launch
`lcAugmentedLaunch (0,1,0,x₀) (√x₀ A) y₀ (x₀√x₀ B) 0 0`; the variation is
`(0, (d₀, e₀, 0, mY·i, mP·i))`, with `e₀ + d₀ √x₀ A/2 > 0` (inner divided angular momentum),
`y₀ mP - x₀√x₀ B mY ≥ 0` (exterior divided angular momentum) and `d₀ + mY/(2 y₀) ≥ 0` (divided
angle). -/
theorem sepG_first_event_radial (x₀ y₀ A B d₀ e₀ mY mP : ℝ) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (hsep : RadialSepAFwd' x₀ y₀ A B) (hA : 0 < A) (hpar : A^2/2 - 1/x₀ = 0)
    (hWin : 0 < e₀ + d₀ * (Real.sqrt x₀ * A) / 2)
    (hβ : 0 ≤ y₀ * mP - (x₀ * Real.sqrt x₀ * B) * mY)
    (hD : 0 ≤ d₀ + mY / (2 * y₀)) :
    ∃ l r κ δ : ℝ, 0 < l ∧ l < r ∧ 0 < κ ∧ 0 < δ ∧
      ∀ x : LCParameterState,
      x ∈ Metric.ball (lcAugmentedLaunch (0,1,0,x₀) (Real.sqrt x₀ * A) y₀
        (x₀ * Real.sqrt x₀ * B) 0 0) δ →
      lcAugmentedReflect x ∈ Metric.ball (lcAugmentedLaunch (0,1,0,x₀) (Real.sqrt x₀ * A) y₀
        (x₀ * Real.sqrt x₀ * B) 0 0) δ →
      ∀ J : ℝ, J ≠ 0 →
      ‖(2*J)⁻¹ • (x - lcAugmentedReflect x) -
        ((0 : LCParameters), ((d₀ : ℂ), (e₀ : ℂ), (0 : ℝ), (mY : ℂ) * Complex.I,
          (mP : ℂ) * Complex.I))‖ ≤ κ →
      0 ≤ lcAlignedRealCoordinate x / J →
      (∃ Z : ℝ → LCParameterState, Z 0 = x ∧
        ∀ t ∈ Set.Icc 0 r, HasDerivAt Z (lcAugmentedField (Z t)) t) ∧
      ∀ Z : ℝ → LCParameterState,
        (∀ t ∈ Set.Icc 0 r, HasDerivAt Z (lcAugmentedField (Z t)) t) → Z 0 = x →
        LCFirstEvent Z l r J := by
  obtain ⟨⟨hfwd, hout⟩, hE⟩ := hsep
  have hr : 0 < Real.sqrt x₀ := Real.sqrt_pos.2 hx₀
  have hsq : Real.sqrt x₀ ^ 2 = x₀ := Real.sq_sqrt hx₀.le
  have hκ : 0 < x₀ * Real.sqrt x₀ := mul_pos hx₀ hr
  set Al := Real.sqrt x₀ * A with hAl
  have hAl0 : 0 < Al := mul_pos hr hA
  have hAl2 : Al ^ 2 / 2 = x₀ * (A ^ 2 / 2) := by rw [hAl, mul_pow, hsq]; ring
  have hA2 : A ^ 2 / 2 = 1 / x₀ := by linarith
  have hAl1 : Al ^ 2 / 2 = 1 := by
    rw [hAl2, hA2]; field_simp
  have hh0 : Al ^ 2 / 2 - 1 = 0 := by linarith
  have hin : SepInner ((Real.sqrt x₀ * A) ^ 2 / 2 - 1) (radialParabolic Al) (fun _ => -Al/2) := by
    rw [← hAl, hh0]; exact sepInner_parabolic Al
  have hζ0 : radialParabolic Al 0 = 1 := by simp [radialParabolic]
  have hζ'0 : (fun _ : ℝ => -Al/2) 0 = -(Real.sqrt x₀ * A) / 2 := by simp [hAl]
  -- the first collision of body A
  obtain ⟨s₁, hs₁, hz₁⟩ := hfwd
  obtain ⟨l, hlleast, hl0, hlz, -, hlpos, hlcol⟩ :=
    radial_forward_collision_of_zero 1 x₀ (-A) one_pos hx₀ ⟨s₁, hs₁, hz₁⟩
  set TA := radialClock 1 x₀ (-A) l with hTA
  have hTApos : 0 < TA := by
    have hcont : Continuous fun r => radialZeta 1 x₀ (-A) r ^ 2 :=
      (radialZeta_continuous 1 x₀ (-A) one_pos hx₀).pow 2
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 l) (fun x hx => ?_) hl0
    exact pow_pos (hlpos x ⟨hx.1.le, hx.2⟩) 2
  have hbefore : (∃ s, 0 < s ∧ radialZeta 1 y₀ B s = 0) → TA < radialCollisionTime 1 y₀ B := by
    intro hz
    rcases hout with hn | hlt
    · exact absurd hz hn
    · have : radialTc x₀ (-A) = TA := hlcol
      rw [← this]
      exact hlt
  obtain ⟨η, hη, R, Rv, hR0, hRv0, hR⟩ :=
    radial_kepler_exists_before_collision 1 y₀ B one_pos hy₀ hTApos hbefore
  have hex := sep_exterior_scaled (T := TA) (η := η) hx₀
    (R := R) (Rv := Rv) (fun t ht => by
      obtain ⟨h1, h2, h3, -⟩ := hR t ht
      exact ⟨h1, h2, h3⟩)
  have hsa : -η / (x₀ * Real.sqrt x₀) < 0 := div_neg_of_neg_of_pos (by linarith) hκ
  have hsepT : ∀ T : ℝ, 0 < T → radialParabolic Al T = 0 →
      (∀ μ ∈ Set.Ioo 0 T, radialParabolic Al μ ≠ 0) →
      sepClock (radialParabolic Al) T < (TA + η) / (x₀ * Real.sqrt x₀) := by
    intro T hT hzT hfirst
    have hrz : ∀ s, radialZeta 1 x₀ (-A) s = Real.sqrt x₀ * radialParabolic Al (s / Real.sqrt x₀) :=
      sep_radialZeta_eq hx₀ hin hζ0 hζ'0
    have hzs : radialZeta 1 x₀ (-A) (Real.sqrt x₀ * T) = 0 := by
      rw [hrz, mul_div_cancel_left₀ _ hr.ne', hzT, mul_zero]
    have hleast : l = Real.sqrt x₀ * T := by
      apply le_antisymm
      · exact hlleast.2 ⟨mul_pos hr hT, hzs⟩
      · by_contra hlt
        have hlt' : l / Real.sqrt x₀ < T := by
          rw [div_lt_iff₀ hr]; linarith [not_le.1 hlt]
        have hz' : radialParabolic Al (l / Real.sqrt x₀) = 0 := by
          have := hrz l
          rw [hlz] at this
          exact (mul_eq_zero.1 this.symm).resolve_left hr.ne'
        exact hfirst _ ⟨div_pos hl0 hr, hlt'⟩ hz'
    have hcl := sep_radialClock_eq hx₀ hin hζ0 hζ'0 l
    have hlT : l / Real.sqrt x₀ = T := by rw [hleast]; field_simp
    rw [hlT] at hcl
    have : sepClock (radialParabolic Al) T = TA / (x₀ * Real.sqrt x₀) := by
      rw [eq_div_iff hκ.ne', hTA, hcl]; ring
    rw [this]
    exact div_lt_div_of_pos_right (by linarith) hκ
  -- the core theorem
  set B' := x₀ * Real.sqrt x₀ * B with hB'
  have hexR : SepExterior x₀ (fun s => R (x₀ * Real.sqrt x₀ * s))
      (fun s => x₀ * Real.sqrt x₀ * Rv (x₀ * Real.sqrt x₀ * s))
      (-η / (x₀ * Real.sqrt x₀)) ((TA + η) / (x₀ * Real.sqrt x₀)) := hex
  have hR0' : (fun s => R (x₀ * Real.sqrt x₀ * s)) 0 = y₀ := by simpa using hR0
  have hRv0' : (fun s => x₀ * Real.sqrt x₀ * Rv (x₀ * Real.sqrt x₀ * s)) 0 = B' := by
    simp [hRv0, hB']
  have hcol : ∃ T, 0 < T ∧ radialParabolic Al T = 0 ∧ (fun _ : ℝ => -Al/2) T < 0 ∧
      ∀ s ∈ Set.Ico 0 T, 0 < radialParabolic Al s := by
    obtain ⟨T, hT, hz, hv, hpos, -⟩ := sep_parabolic_collision hAl0
    exact ⟨T, hT, hz, hv, hpos⟩
  obtain ⟨l', r', κ', δ', hl', hlr', hκ', hδ', hevent⟩ :=
    separated_general_first_event_core (σ := x₀) (h := 0) (α := mY / y₀)
      (β := y₀ * mP - B' * mY) (ζ := radialParabolic Al) (ζ' := fun _ => -Al/2)
      (d := fun t => d₀ + e₀ * t) (e := fun _ => e₀)
      (R := fun s => R (x₀ * Real.sqrt x₀ * s))
      (Rv := fun s => x₀ * Real.sqrt x₀ * Rv (x₀ * Real.sqrt x₀ * s))
      (sa := -η / (x₀ * Real.sqrt x₀)) (sb := (TA + η) / (x₀ * Real.sqrt x₀))
      hx₀.le hsa (sepInner_parabolic Al) (sepInner_parabolic_linear d₀ e₀) hexR hζ0 hcol hsepT
      (by simp [radialParabolic]; linarith [hWin]) hβ
      (by simp; have : mY / y₀ / 2 = mY / (2 * y₀) := by field_simp
          linarith)
  have hi : sepRefState x₀ 0 (radialParabolic Al) (fun _ => -Al/2)
      (fun s => R (x₀ * Real.sqrt x₀ * s))
      (fun s => x₀ * Real.sqrt x₀ * Rv (x₀ * Real.sqrt x₀ * s)) 0 =
      lcAugmentedLaunch (0,1,0,x₀) Al y₀ B' 0 0 :=
    sepRef_initial_parabolic (k₀ := 0) hAl1 hR0' hRv0'
  have hv0 : sepVarG (mY / y₀) (y₀ * mP - B' * mY) (radialParabolic Al)
      (fun s => R (x₀ * Real.sqrt x₀ * s))
      (fun s => x₀ * Real.sqrt x₀ * Rv (x₀ * Real.sqrt x₀ * s))
      (fun t => d₀ + e₀ * t) (fun _ => e₀) 0 =
      ((0 : LCParameters), ((d₀ : ℂ), (e₀ : ℂ), (0 : ℝ), (mY : ℂ) * Complex.I,
          (mP : ℂ) * Complex.I)) := by
    rw [sepVarG_zero]
    simp only [hR0', hRv0']
    have hy0 : y₀ ≠ 0 := hy₀.ne'
    have e1 : y₀ * (mY / y₀) = mY := by field_simp
    have e2 : B' * (mY / y₀) + (y₀ * mP - B' * mY) / y₀ = mP := by field_simp; ring
    simp [e1, e2]
  rw [hi, hv0] at hevent
  exact ⟨l', r', κ', δ', hl', hlr', hκ', hδ', hevent⟩

/-! ## 4. From an LC first event at the chart of an orbit to the exclusion of a B syzygy -/

theorem bmq_rot_zero {m : Mass} (o : Orbit m) (ω : ℂ) (hω : ‖ω‖ = 1) (s x y : ℝ) (i : Body) :
    bmq (o.rotate ω hω) s x y 0 i = ((bmLam x y : ℝ) : ℂ) * (ω * o.q s i) := by
  simp [bmq, Orbit.rotate, Complex.real_smul]

theorem bmv_rot_zero {m : Mass} (o : Orbit m) (ω : ℂ) (hω : ‖ω‖ = 1) (s x y : ℝ) (i : Body) :
    bmv (o.rotate ω hω) s x y 0 i =
      ((bmLam x y / bmKapLam x y : ℝ) : ℂ) * (ω * o.v s i) := by
  simp [bmv, Orbit.rotate, Complex.real_smul]

theorem relRS_fst {m : Mass} (o : Orbit m) (s l : ℝ) (ω : ℂ) :
    (relRS o s l ω).1 = ((l : ℝ) : ℂ) * (ω * (o.q s 0 - o.q s 1)) := by
  simp [relRS, relState, Complex.real_smul]

theorem relRS_dv {m : Mass} (o : Orbit m) (s l : ℝ) (ω : ℂ) :
    (relRS o s l ω).2.2.1 = ((l : ℝ) : ℂ) * (ω * (o.q s 2 - o.q s 1)) := by
  simp [relRS, relState, Complex.real_smul]

theorem relRS_du {m : Mass} (o : Orbit m) (s l : ℝ) (ω : ℂ) :
    (relRS o s l ω).2.1 = ((l / simKappa l : ℝ) : ℂ) * (ω * (o.v s 0 - o.v s 1)) := by
  simp [relRS, relState, Complex.real_smul]

theorem relRS_dv' {m : Mass} (o : Orbit m) (s l : ℝ) (ω : ℂ) :
    (relRS o s l ω).2.2.2 = ((l / simKappa l : ℝ) : ℂ) * (ω * (o.v s 2 - o.v s 1)) := by
  simp [relRS, relState, Complex.real_smul]

set_option maxHeartbeats 1600000 in
/-- If an LC solution starting at the chart image of the rescaled, rotated relative state of an
orbit has a first event, then the next syzygy of the orbit after `s` is not body-1-middle. -/
theorem lcG_orbit_not_middle {a c ε : ℝ} (ha : 0 < a) (hc : 0 < c) (hε : 0 < ε)
    (o : Orbit (dominantMass a c ε)) {s t₂ lam : ℝ} {ω : ℂ} (hlam : 0 < lam) (hω : ‖ω‖ = 1)
    (hst : s < t₂) (hdom : Set.Icc s t₂ ⊆ o.domain)
    (harea : ∀ t ∈ Set.Ioo s t₂, area (o.q t) ≠ 0) (hzero : area (o.q t₂) = 0)
    {ρ l r J : ℝ} (hρ : 0 < ρ) (hre : (relRS o s lam ω).1.re < 0) (hl : 0 < l) (hlr : l < r)
    (ζ : ℝ → LCParameterState)
    (hζ : ∀ t ∈ Set.Icc 0 r, HasDerivAt ζ (lcAugmentedField (ζ t)) t)
    (hζ0 : ζ 0 = lcChart (dominantMass a c ε 0, dominantMass a c ε 1, dominantMass a c ε 2, ρ)
      (relRS o s lam ω))
    (hFE : LCFirstEvent ζ l r J) : ¬ Middle (o.q t₂) 1 := by
  have hm : PositiveMass (dominantMass a c ε) := dominantMass_positive a c ε ha hc hε
  have hu : (relRS o s lam ω).1 ≠ 0 := fun h => by rw [h] at hre; simp at hre
  obtain ⟨e1, e2, e3, e4⟩ := lcChart_reconstruct
    (dominantMass a c ε 0, dominantMass a c ε 1, dominantMass a c ε 2, ρ) (relRS o s lam ω) hρ hu
  have h0 := hm 0
  have h1 := hm 1
  have h2 := hm 2
  have hab : dominantMass a c ε 0 + dominantMass a c ε 1 ≠ 0 := by positivity
  have hM : dominantMass a c ε 0 + dominantMass a c ε 1 + dominantMass a c ε 2 ≠ 0 := by
    positivity
  have hα : 0 ≤ dominantMass a c ε 0 / (dominantMass a c ε 0 + dominantMass a c ε 1) := by
    positivity
  have hp0 : (ζ 0).1 = (dominantMass a c ε 0, dominantMass a c ε 1, dominantMass a c ε 2, ρ) := by
    rw [hζ0]; rfl
  have hcon : 2*‖(ζ 0).2.2.1‖^2-(dominantMass a c ε 0+dominantMass a c ε 1) =
      (ζ 0).2.2.2.1*‖(ζ 0).2.1‖^2 := by
    rw [hζ0]
    exact lcChart_constraint _ _ hρ hu
  have hZ0 : (ζ 0).2.1 ≠ 0 := by
    rw [hζ0]
    exact lcChart_Z_ne_zero _ _ hρ hu
  have hx : 0 < 1/(2*lam) := by positivity
  have hbl : bmLam (1/(2*lam)) (1/(2*lam)) = lam := by
    unfold bmLam
    field_simp
    ring
  have hkl : bmKapLam (1/(2*lam)) (1/(2*lam)) = simKappa lam := by
    unfold bmKapLam; rw [hbl]
  have harea' : ∀ t ∈ Set.Ioo s t₂, area ((o.rotate ω hω).q t) ≠ 0 := by
    intro t ht
    have := harea t ht
    show area (fun i => ω * o.q t i) ≠ 0
    rwa [area_rotate ω hω]
  have hzero' : area ((o.rotate ω hω).q t₂) = 0 := by
    show area (fun i => ω * o.q t₂ i) = 0
    rw [area_rotate ω hω]; exact hzero
  obtain ⟨hs₂, hnewton, hcf, harea'', hzero''⟩ :=
    bm_wing_hypotheses (o.rotate ω hω) hx hx hst hdom harea' hzero'
  have hdiff0 : bmq (o.rotate ω hω) s (1/(2*lam)) (1/(2*lam)) 0 0 -
      bmq (o.rotate ω hω) s (1/(2*lam)) (1/(2*lam)) 0 1 = (relRS o s lam ω).1 := by
    rw [bmq_rot_zero, bmq_rot_zero, relRS_fst, hbl]
    ring
  have hdiff2 : bmq (o.rotate ω hω) s (1/(2*lam)) (1/(2*lam)) 0 2 -
      bmq (o.rotate ω hω) s (1/(2*lam)) (1/(2*lam)) 0 1 = (relRS o s lam ω).2.2.1 := by
    rw [bmq_rot_zero, bmq_rot_zero, relRS_dv, hbl]
    ring
  have hvdiff0 : bmv (o.rotate ω hω) s (1/(2*lam)) (1/(2*lam)) 0 0 -
      bmv (o.rotate ω hω) s (1/(2*lam)) (1/(2*lam)) 0 1 = (relRS o s lam ω).2.1 := by
    rw [bmv_rot_zero, bmv_rot_zero, relRS_du, hbl, hkl]
    ring
  have hvdiff2 : bmv (o.rotate ω hω) s (1/(2*lam)) (1/(2*lam)) 0 2 -
      bmv (o.rotate ω hω) s (1/(2*lam)) (1/(2*lam)) 0 1 = (relRS o s lam ω).2.2.2 := by
    rw [bmv_rot_zero, bmv_rot_zero, relRS_dv', hbl, hkl]
    ring
  have hts : s ∈ (o.rotate ω hω).domain := hdom ⟨le_rfl, hst.le⟩
  have hq0 : bmq (o.rotate ω hω) s (1/(2*lam)) (1/(2*lam)) 0 =
      jacobiPositions (dominantMass a c ε 0) (dominantMass a c ε 1) (dominantMass a c ε 2)
        (ρ • (ζ 0).2.1^2) (ζ 0).2.2.2.2.1 := by
    have hr := centeredRelativeState_recover (dominantMass a c ε)
      (bmq (o.rotate ω hω) s (1/(2*lam)) (1/(2*lam)) 0)
      (bm_mass_sum_ne hm) (bm_centered (o.rotate ω hω) hts _ _)
    rw [hdiff0, hdiff2] at hr
    rw [hζ0, e1, e2]
    unfold jacobiPositions
    rw [sub_add_cancel]
    exact hr.symm
  have hv0 : bmv (o.rotate ω hω) s (1/(2*lam)) (1/(2*lam)) 0 =
      jacobiPositions (dominantMass a c ε 0) (dominantMass a c ε 1) (dominantMass a c ε 2)
        ((ρ/(ρ*Real.sqrt ρ)) • ((‖(ζ 0).2.1‖^2)⁻¹ • (2*(ζ 0).2.1*(ζ 0).2.2.1)))
        ((ρ*Real.sqrt ρ)⁻¹ • (ζ 0).2.2.2.2.2) := by
    have hr := centeredRelativeState_recover (dominantMass a c ε)
      (bmv (o.rotate ω hω) s (1/(2*lam)) (1/(2*lam)) 0)
      (bm_mass_sum_ne hm) (bm_zeroMomentum (o.rotate ω hω) hts _ _)
    rw [hvdiff0, hvdiff2] at hr
    rw [hζ0, e3, e4]
    unfold jacobiPositions
    rw [sub_add_cancel]
    exact hr.symm
  have hmid := lcG_next_syzygy_not_middle hρ hα hab hM hl hlr ζ hζ hp0 hcon hZ0 hFE
    (bmq (o.rotate ω hω) s (1/(2*lam)) (1/(2*lam)))
    (bmv (o.rotate ω hω) s (1/(2*lam)) (1/(2*lam))) 0
    ((t₂-s)*bmKapLam (1/(2*lam)) (1/(2*lam))) hs₂ (by
      intro t ht i
      have := hnewton t ht i
      rw [mass_vec_eq] at this ⊢
      exact this) hcf hq0 hv0 harea'' hzero''
  rw [bm_middle_iff _ s _ _ hx hx, bm_time_inv hx hx] at hmid
  intro hM2
  exact hmid ((middle_rotate_iff ω (by intro h; rw [h] at hω; simp at hω) (o.q t₂) 1).2 hM2)

/-! ## 5. The core separated wing -/

/-- The chart at the radial reference is the launch state. -/
theorem lcChart_ref {σ U y V : ℝ} (hσ : 0 < σ) :
    lcChart (0,1,0,σ) (-(σ:ℂ), (U:ℂ), (y:ℂ), (V:ℂ)) =
      lcAugmentedLaunch (0,1,0,σ) (Real.sqrt σ * U) y (σ * Real.sqrt σ * V) 0 0 := by
  have hσ0 : σ ≠ 0 := hσ.ne'
  have hσC : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ0
  have hs : 0 < Real.sqrt σ := Real.sqrt_pos.mpr hσ
  have hx : (-σ⁻¹ : ℝ) • (-(σ:ℂ)) = 1 := by
    simp [Complex.real_smul]; field_simp
  have hZ : lcChartZ σ (-(σ:ℂ)) = Complex.I := by
    unfold lcChartZ; rw [hx]; simp
  have hW : lcChartW σ (-(σ:ℂ)) (U:ℂ) = ((-(Real.sqrt σ * U / 2) : ℝ) : ℂ) * Complex.I := by
    unfold lcChartW; rw [hZ]
    simp only [Complex.conj_I]
    have : σ * Real.sqrt σ / (2*σ) = Real.sqrt σ / 2 := by field_simp
    rw [this]; push_cast; ring
  have hZn : ‖lcChartZ σ (-(σ:ℂ))‖ = 1 := by rw [hZ]; simp
  have hWn : ‖lcChartW σ (-(σ:ℂ)) (U:ℂ)‖^2 = (Real.sqrt σ * U / 2)^2 := by
    rw [hW, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  dsimp only [lcChart, lcAugmentedLaunch, lcLaunchState]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
  · exact hZ
  · simp only
    rw [hW]
    push_cast
    ring
  · simp only
    rw [hWn, hZn]
    have : Real.sqrt σ ^ 2 = σ := Real.sq_sqrt hσ.le
    simp only [one_pow, div_one]
    nlinarith
  · simp
  · simp [Complex.real_smul]

/-- The aligned real coordinate of the chart is nonnegative when `Im (conj u v) ≤ 0`
(the aligned imaginary coordinate being positive). -/
theorem lcChart_real_nonneg (p : LCParameters) (S : HState) (hσ : 0 < p.2.2.2)
    (hu : S.1 ≠ 0) (hY : 0 < (lcChart p S).2.2.2.2.1.re)
    (hE : 0 < lcAlignedImagCoordinate (lcChart p S))
    (hang : (star S.1 * S.2.2.1).im ≤ 0) : 0 ≤ lcAlignedRealCoordinate (lcChart p S) := by
  obtain ⟨e1, e2, -, -⟩ := lcChart_reconstruct p S hσ hu
  have hfac := lc_aligned_collinearity_factorization (lcChart p S).2.1
    (lcChart p S).2.2.2.2.1 hY
  have hZ2 : (lcChart p S).2.1^2 = (p.2.2.2⁻¹ : ℝ) • S.1 := by
    have : (lcChart p S).2.1^2 = (p.2.2.2⁻¹ : ℝ) • (p.2.2.2 • (lcChart p S).2.1^2) := by
      rw [smul_smul, inv_mul_cancel₀ hσ.ne', one_smul]
    rw [this, e1]
  have hlhs : (star (lcChart p S).2.2.2.2.1 * (lcChart p S).2.1^2).im =
      -(p.2.2.2⁻¹) * (star S.1 * S.2.2.1).im := by
    rw [hZ2, e2]
    simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  have hpos : 0 < ‖(lcChart p S).2.2.2.2.1‖ + (lcChart p S).2.2.2.2.1.re :=
    add_pos_of_nonneg_of_pos (norm_nonneg _) hY
  have hnn : 0 ≤ -(p.2.2.2⁻¹) * (star S.1 * S.2.2.1).im := by
    have : 0 < p.2.2.2⁻¹ := inv_pos.mpr hσ
    nlinarith
  rw [hlhs] at hfac
  change 0 ≤ lcAlignedReal (lcChart p S).2.1 (lcChart p S).2.2.2.2.1
  by_contra hneg
  rw [not_le] at hneg
  have : (‖(lcChart p S).2.2.2.2.1‖ + (lcChart p S).2.2.2.2.1.re) *
      lcAlignedReal (lcChart p S).2.1 (lcChart p S).2.2.2.2.1 *
      lcAlignedImag (lcChart p S).2.1 (lcChart p S).2.2.2.2.1 < 0 := by
    have h1 := mul_neg_of_pos_of_neg hpos hneg
    exact mul_neg_of_neg_of_pos h1 hE
  linarith

theorem helioReflect_dist (S S₀ : HState) (h₀ : helioReflect S₀ = S₀) :
    dist (helioReflect S) S₀ = dist S S₀ := by
  rw [dist_eq_norm, dist_eq_norm]
  conv_lhs => rw [← h₀, ← map_sub]
  exact helioReflect_norm _

/-- Imaginary data: `(2J)⁻¹ (S - R S)` is the imaginary vector of the divided imaginary parts. -/
theorem helio_sub_reflect (S : HState) (J : ℝ) (hJ : 0 < J) :
    (2*J)⁻¹ • (S - helioReflect S) =
      (((S.1.im / J : ℝ) : ℂ) * Complex.I, ((S.2.1.im / J : ℝ) : ℂ) * Complex.I,
       ((S.2.2.1.im / J : ℝ) : ℂ) * Complex.I, ((S.2.2.2.im / J : ℝ) : ℂ) * Complex.I) := by
  have hJ0 : J ≠ 0 := hJ.ne'
  have key : ∀ z : ℂ, (2*J)⁻¹ • (z - starRingEnd ℂ z) = ((z.im / J : ℝ) : ℂ) * Complex.I := by
    intro z
    apply Complex.ext <;> simp [Complex.real_smul] <;> field_simp <;> ring
  rw [helioReflect_apply]
  exact Prod.ext (key _) (Prod.ext (key _) (Prod.ext (key _) (key _)))

theorem norm_imag_vec (m₁ m₂ m₃ m₄ : ℝ) :
    ‖(((m₁ : ℝ) : ℂ) * Complex.I, ((m₂ : ℝ) : ℂ) * Complex.I,
      ((m₃ : ℝ) : ℂ) * Complex.I, ((m₄ : ℝ) : ℂ) * Complex.I)‖ =
      max |m₁| (max |m₂| (max |m₃| |m₄|)) := by
  simp [Prod.norm_def, Complex.norm_real]

set_option maxHeartbeats 3200000 in
/-- **Core separated wing.**  Let `ρ₁ < ρ₂` be positive radii, `U₁ > 0`, `V₂ < 0` radial velocities
(both bodies inbound) with parabolic energies `U₁²/2 = 1/ρ₁`, `V₂²/2 = 1/ρ₂`, and let
`(μu, μdu, μv, μdv)` be fixed divided imaginary data with

* `ρ₁ μdu + U₁ μu > 0` (inner divided angular momentum `-Im(conj u du)/J > 0`),
* `ρ₂ μdv - V₂ μv ≥ 0` (exterior divided angular momentum `Im(conj v dv)/J ≥ 0`),
* `ρ₁ μv + ρ₂ μu ≥ 0` (divided angle `-Im(conj u v)/J ≥ 0`).

Then for small `ε`, every orbit of the dominant-mass problem whose rescaled rotated relative state
`relRS o s λ ω` at `s` is within `δ` of `(-ρ₁, U₁, ρ₂, V₂)`, whose imaginary parts divided by
`J > 0` are within `δ` of `(μu, μdu, μv, μdv)` componentwise, with `Im (conj u v) ≤ 0`, and with
next syzygy at `t₂` (area nonzero on `(s,t₂)`, zero at `t₂`), has `t₂` not body-1-middle. -/
theorem core_separated_wing (a c ρ₁ ρ₂ U₁ V₂ μu μdu μv μdv : ℝ) (ha : 0 < a) (hc : 0 < c)
    (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂) (hU : 0 < U₁) (hV : V₂ < 0)
    (hUe : U₁^2/2 = 1/ρ₁) (hVe : V₂^2/2 = 1/ρ₂)
    (hin : 0 < ρ₁*μdu + U₁*μu) (hext : 0 ≤ ρ₂*μdv - V₂*μv) (hang : 0 ≤ ρ₁*μv + ρ₂*μu) :
    ∃ δ > (0:ℝ), ∀ ε : ℝ, 0 < ε → ε < δ →
      ∀ (o : Orbit (dominantMass a c ε)) (s t₂ lam : ℝ) (ω : ℂ) (J : ℝ),
      0 < lam → ‖ω‖ = 1 → 0 < J → s < t₂ →
      Set.Icc s t₂ ⊆ o.domain → (∀ t ∈ Set.Ioo s t₂, area (o.q t) ≠ 0) → area (o.q t₂) = 0 →
      dist (relRS o s lam ω) (-(ρ₁:ℂ), (U₁:ℂ), (ρ₂:ℂ), (V₂:ℂ)) < δ →
      |(relRS o s lam ω).1.im / J - μu| < δ → |(relRS o s lam ω).2.1.im / J - μdu| < δ →
      |(relRS o s lam ω).2.2.1.im / J - μv| < δ →
      |(relRS o s lam ω).2.2.2.im / J - μdv| < δ →
      (star (relRS o s lam ω).1 * (relRS o s lam ω).2.2.1).im ≤ 0 →
      ¬ Middle (o.q t₂) 1 := by
  have hρ₂ : 0 < ρ₂ := hρ₁.trans hρ
  have hs1 : 0 < Real.sqrt ρ₁ := Real.sqrt_pos.mpr hρ₁
  -- radial separation
  have hE1 : (-U₁)^2/2 - 1/ρ₁ = 0 := by rw [neg_sq]; linarith
  have hE2 : V₂^2/2 - 1/ρ₂ = 0 := by linarith
  have hsep : RadialSepAFwd' ρ₁ ρ₂ U₁ V₂ := by
    refine ⟨⟨radialFwd_of_inbound ρ₁ (-U₁) hρ₁ hE1.ge (by linarith), ?_⟩, by
      rw [← neg_sq]; exact hE1.le⟩
    rcases radial_para_cmp ρ₁ ρ₂ (-U₁) V₂ hρ₁ hρ₂ (by linarith) hV hE1 hE2 with
      ⟨-, ht⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inr ht
    · linarith
    · linarith
  -- the variation data
  set d₀ : ℝ := μu/(2*ρ₁) with hd₀
  set e₀ : ℝ := ρ₁*Real.sqrt ρ₁/(2*ρ₁) * (μdu + U₁*(μu/(2*ρ₁))) with he₀
  set mP : ℝ := ρ₁*Real.sqrt ρ₁ * μdv with hmP
  have hsq : Real.sqrt ρ₁ * Real.sqrt ρ₁ = ρ₁ := Real.mul_self_sqrt hρ₁.le
  have hWin : 0 < e₀ + d₀ * (Real.sqrt ρ₁ * U₁) / 2 := by
    have : e₀ + d₀ * (Real.sqrt ρ₁ * U₁) / 2 =
        Real.sqrt ρ₁ / (2*ρ₁) * (ρ₁*μdu + U₁*μu) := by
      rw [he₀, hd₀]; field_simp; nlinarith [hsq]
    rw [this]; positivity
  have hβ : 0 ≤ ρ₂ * mP - (ρ₁ * Real.sqrt ρ₁ * V₂) * μv := by
    have : ρ₂ * mP - (ρ₁ * Real.sqrt ρ₁ * V₂) * μv =
        ρ₁ * Real.sqrt ρ₁ * (ρ₂*μdv - V₂*μv) := by rw [hmP]; ring
    rw [this]; positivity
  have hD : 0 ≤ d₀ + μv / (2*ρ₂) := by
    have : d₀ + μv / (2*ρ₂) = (ρ₁*μv + ρ₂*μu) / (2*ρ₁*ρ₂) := by
      rw [hd₀]; field_simp; ring
    rw [this]; positivity
  obtain ⟨l, r, κ, δ₁, hl, hlr, hκ, hδ₁, hev⟩ :=
    sepG_first_event_radial ρ₁ ρ₂ U₁ V₂ d₀ e₀ μv mP hρ₁ hρ₂ hsep hU
      (by linarith [hE1, neg_sq U₁]) hWin hβ hD
  -- the chart family
  set S₀ : HState := (-(ρ₁:ℂ), (U₁:ℂ), (ρ₂:ℂ), (V₂:ℂ)) with hS₀
  have hreS₀ : S₀.1.re < 0 := by simp [hS₀]; exact hρ₁
  obtain ⟨D, hDline, hsec, hcont⟩ := lcChart_family a c ρ₁ hρ₁ S₀ hreS₀
  have hγ0 : lcChart (0,1,0,ρ₁) S₀ =
      lcAugmentedLaunch (0,1,0,ρ₁) (Real.sqrt ρ₁ * U₁) ρ₂ (ρ₁ * Real.sqrt ρ₁ * V₂) 0 0 :=
    lcChart_ref hρ₁
  set w : HState := (((μu:ℝ):ℂ)*Complex.I, ((μdu:ℝ):ℂ)*Complex.I, ((μv:ℝ):ℂ)*Complex.I,
    ((μdv:ℝ):ℂ)*Complex.I) with hw
  have hDw : D w = ((0 : LCParameters), ((d₀ : ℂ), (e₀ : ℂ), (0 : ℝ), (μv : ℂ) * Complex.I,
          (mP : ℂ) * Complex.I)) :=
    (hDline w).unique (lcChart_deriv_ref (σ := ρ₁) (U := U₁) (y := ρ₂) (V := V₂) hρ₁
      μu μdu μv μdv)
  -- positivity of the aligned imaginary coordinate and exterior real part near the reference
  have hYref : 0 < (lcAugmentedLaunch (0,1,0,ρ₁) (Real.sqrt ρ₁ * U₁) ρ₂
      (ρ₁ * Real.sqrt ρ₁ * V₂) 0 0).2.2.2.2.1.re := by
    simp [lcAugmentedLaunch, lcLaunchState]; exact hρ₂
  have hcE : ContinuousAt lcAlignedImagCoordinate (lcAugmentedLaunch (0,1,0,ρ₁)
      (Real.sqrt ρ₁ * U₁) ρ₂ (ρ₁ * Real.sqrt ρ₁ * V₂) 0 0) :=
    (lc_aligned_imag_contDiffAt hYref).continuousAt
  have hEref : 0 < lcAlignedImagCoordinate (lcAugmentedLaunch (0,1,0,ρ₁)
      (Real.sqrt ρ₁ * U₁) ρ₂ (ρ₁ * Real.sqrt ρ₁ * V₂) 0 0) := by
    simp [lcAlignedImagCoordinate, lcAlignedImag, lcAugmentedLaunch, lcLaunchState]
  obtain ⟨rE, hrE, hEball⟩ := Metric.continuousAt_iff.1 hcE _ hEref
  have hYc : ContinuousAt (fun x : LCParameterState => x.2.2.2.2.1.re) (lcAugmentedLaunch (0,1,0,ρ₁)
      (Real.sqrt ρ₁ * U₁) ρ₂ (ρ₁ * Real.sqrt ρ₁ * V₂) 0 0) := by fun_prop
  obtain ⟨rY, hrY, hYball⟩ := Metric.continuousAt_iff.1 hYc _ hYref
  -- constants
  set η : ℝ := κ/(2*(‖w‖+1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨δs, hδs, hsec'⟩ := hsec η hη0
  obtain ⟨δc, hδc, hcont'⟩ := hcont (min (min δ₁ rE) rY)
    (lt_min (lt_min hδ₁ hrE) hrY)
  have hδ3 : 0 < κ/(2*(‖D‖+1)) := by positivity
  refine ⟨min (min δs δc) (min (min ρ₁ 1) (κ/(2*(‖D‖+1)))),
    lt_min (lt_min hδs hδc) (lt_min (lt_min hρ₁ one_pos) hδ3), ?_⟩
  intro ε hε0 hεδ o s t₂ lam ω J hlam hω hJ hst hdom harea hzero hdist hd1 hd2 hd3 hd4 hang0
  have hεs : |ε| < δs := by
    rw [abs_of_pos hε0]; exact lt_of_lt_of_le hεδ ((min_le_left _ _).trans (min_le_left _ _))
  have hεc : |ε| < δc := by
    rw [abs_of_pos hε0]; exact lt_of_lt_of_le hεδ ((min_le_left _ _).trans (min_le_right _ _))
  have hδ₀ : ∀ d, (d = ρ₁ ∨ d = 1 ∨ d = κ/(2*(‖D‖+1))) →
      min (min δs δc) (min (min ρ₁ 1) (κ/(2*(‖D‖+1)))) ≤ d := by
    intro d hd
    rcases hd with rfl | rfl | rfl
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    · exact (min_le_right _ _).trans (min_le_right _ _)
  set δ := min (min δs δc) (min (min ρ₁ 1) (κ/(2*(‖D‖+1)))) with hδdef
  have hδρ : δ ≤ ρ₁ := hδ₀ _ (Or.inl rfl)
  have hδ1 : δ ≤ 1 := hδ₀ _ (Or.inr (Or.inl rfl))
  have hδD : δ ≤ κ/(2*(‖D‖+1)) := hδ₀ _ (Or.inr (Or.inr rfl))
  have hδsc : δ ≤ δs := (min_le_left _ _).trans (min_le_left _ _)
  have hδcc : δ ≤ δc := (min_le_left _ _).trans (min_le_right _ _)
  set S := relRS o s lam ω with hSdef
  have hdS : dist S S₀ < δs := lt_of_lt_of_le hdist hδsc
  have hdSc : dist S S₀ < δc := lt_of_lt_of_le hdist hδcc
  have hSre : S.1.re < 0 := by
    have h1 : dist S.1 S₀.1 ≤ dist S S₀ := by
      rw [Prod.dist_eq]; exact le_max_left _ _
    have h2 : |S.1.re + ρ₁| ≤ ‖S.1 - S₀.1‖ := by
      have := Complex.abs_re_le_norm (S.1 - S₀.1)
      simpa [hS₀] using this
    rw [dist_eq_norm] at h1
    have h3 := abs_lt.mp (lt_of_le_of_lt (h2.trans h1) (lt_of_lt_of_le hdist hδρ))
    linarith [h3.2]
  have hSne : S.1 ≠ 0 := fun h => by rw [h] at hSre; simp at hSre
  have hRS : helioReflect S₀ = S₀ := by
    simp [helioReflect_apply, hS₀, Complex.conj_ofReal]
  have hdR : dist (helioReflect S) S₀ = dist S S₀ := helioReflect_dist S S₀ hRS
  have hRre : (helioReflect S).1.re < 0 := by simpa [helioReflect_apply] using hSre
  -- identification of the parameters
  have hpε : (dominantMass a c ε 0, dominantMass a c ε 1, dominantMass a c ε 2, ρ₁) =
      (ε*a, 1, ε*c, ρ₁) := rfl
  have hcS := hcont' ε hεc S hdSc
  have hcR := hcont' ε hεc (helioReflect S) (by rw [hdR]; exact hdSc)
  rw [hγ0] at hcS hcR
  have hbS : lcChart (ε*a,1,ε*c,ρ₁) S ∈ Metric.ball (lcAugmentedLaunch (0,1,0,ρ₁)
      (Real.sqrt ρ₁ * U₁) ρ₂ (ρ₁ * Real.sqrt ρ₁ * V₂) 0 0) δ₁ := by
    rw [Metric.mem_ball]
    exact lt_of_lt_of_le hcS ((min_le_left _ _).trans (min_le_left _ _))
  have hbR : lcAugmentedReflect (lcChart (ε*a,1,ε*c,ρ₁) S) ∈ Metric.ball (lcAugmentedLaunch
      (0,1,0,ρ₁) (Real.sqrt ρ₁ * U₁) ρ₂ (ρ₁ * Real.sqrt ρ₁ * V₂) 0 0) δ₁ := by
    rw [← lcChart_reflect (ε*a,1,ε*c,ρ₁) S hρ₁ hSre, Metric.mem_ball]
    exact lt_of_lt_of_le hcR ((min_le_left _ _).trans (min_le_left _ _))
  -- the secant
  have hsecS := hsec' ε hεs S (helioReflect S) hdS (by rw [hdR]; exact hdS)
  have hwm := helio_sub_reflect S J hJ
  have hwmw : ‖(2*J)⁻¹ • (S - helioReflect S) - w‖ ≤ δ := by
    rw [hwm, hw]
    have : ((((S.1.im / J : ℝ) : ℂ) * Complex.I, ((S.2.1.im / J : ℝ) : ℂ) * Complex.I,
        ((S.2.2.1.im / J : ℝ) : ℂ) * Complex.I, ((S.2.2.2.im / J : ℝ) : ℂ) * Complex.I) : HState) -
        (((μu:ℝ):ℂ)*Complex.I, ((μdu:ℝ):ℂ)*Complex.I, ((μv:ℝ):ℂ)*Complex.I,
          ((μdv:ℝ):ℂ)*Complex.I) =
        ((((S.1.im / J - μu : ℝ)) : ℂ) * Complex.I, (((S.2.1.im / J - μdu : ℝ)) : ℂ) * Complex.I,
         (((S.2.2.1.im / J - μv : ℝ)) : ℂ) * Complex.I,
         (((S.2.2.2.im / J - μdv : ℝ)) : ℂ) * Complex.I) := by
      ext <;> simp [sub_mul]
    rw [this, norm_imag_vec]
    exact max_le hd1.le (max_le hd2.le (max_le hd3.le hd4.le))
  have hnS : ‖S - helioReflect S‖ = 2*J*‖(2*J)⁻¹ • (S - helioReflect S)‖ := by
    have h2J : (0:ℝ) < 2*J := by positivity
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h2J)]
    field_simp
  have hnw : ‖(2*J)⁻¹ • (S - helioReflect S)‖ ≤ ‖w‖ + 1 := by
    have h3 : ‖(2*J)⁻¹ • (S - helioReflect S)‖ ≤ ‖w‖ + ‖(2*J)⁻¹ • (S - helioReflect S) - w‖ := by
      have := norm_le_insert' ((2*J)⁻¹ • (S - helioReflect S)) w
      linarith
    linarith
  have hnorm : ‖(2*J)⁻¹ • (lcChart (ε*a,1,ε*c,ρ₁) S -
      lcAugmentedReflect (lcChart (ε*a,1,ε*c,ρ₁) S)) -
      ((0 : LCParameters), ((d₀ : ℂ), (e₀ : ℂ), (0 : ℝ), (μv : ℂ) * Complex.I,
          (mP : ℂ) * Complex.I))‖ ≤ κ := by
    rw [← lcChart_reflect (ε*a,1,ε*c,ρ₁) S hρ₁ hSre, ← hDw]
    have e : (2*J)⁻¹ • (lcChart (ε*a,1,ε*c,ρ₁) S - lcChart (ε*a,1,ε*c,ρ₁) (helioReflect S)) -
        D w = (2*J)⁻¹ • ((lcChart (ε*a,1,ε*c,ρ₁) S - lcChart (ε*a,1,ε*c,ρ₁) (helioReflect S)) -
          D (S - helioReflect S)) + D ((2*J)⁻¹ • (S - helioReflect S) - w) := by
      simp only [map_sub, map_smul, smul_sub]
      abel
    rw [e]
    have h2J : (0:ℝ) < 2*J := by positivity
    have t1 : ‖(2*J)⁻¹ • ((lcChart (ε*a,1,ε*c,ρ₁) S -
        lcChart (ε*a,1,ε*c,ρ₁) (helioReflect S)) - D (S - helioReflect S))‖ ≤ κ/2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h2J)]
      have h4 := hsecS
      rw [hnS] at h4
      have : (2*J)⁻¹ * (η * (2*J*‖(2*J)⁻¹ • (S - helioReflect S)‖)) =
          η * ‖(2*J)⁻¹ • (S - helioReflect S)‖ := by field_simp
      calc (2*J)⁻¹ * ‖(lcChart (ε*a,1,ε*c,ρ₁) S - lcChart (ε*a,1,ε*c,ρ₁) (helioReflect S)) -
            D (S - helioReflect S)‖
          ≤ (2*J)⁻¹ * (η * (2*J*‖(2*J)⁻¹ • (S - helioReflect S)‖)) :=
            mul_le_mul_of_nonneg_left h4 (inv_pos.mpr h2J).le
        _ = η * ‖(2*J)⁻¹ • (S - helioReflect S)‖ := this
        _ ≤ η * (‖w‖ + 1) := mul_le_mul_of_nonneg_left hnw hη0.le
        _ = κ/2 := by rw [hη]; field_simp
    have t2 : ‖D ((2*J)⁻¹ • (S - helioReflect S) - w)‖ ≤ κ/2 := by
      calc ‖D ((2*J)⁻¹ • (S - helioReflect S) - w)‖
          ≤ ‖D‖ * ‖(2*J)⁻¹ • (S - helioReflect S) - w‖ := D.le_opNorm _
        _ ≤ ‖D‖ * δ := mul_le_mul_of_nonneg_left hwmw (norm_nonneg _)
        _ ≤ (‖D‖+1) * (κ/(2*(‖D‖+1))) :=
            mul_le_mul (by linarith) hδD (by positivity) (by positivity)
        _ = κ/2 := by field_simp
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ κ/2 + κ/2 := add_le_add t1 t2
      _ = κ := by ring
  -- aligned real coordinate
  have hxY : 0 < (lcChart (ε*a,1,ε*c,ρ₁) S).2.2.2.2.1.re := by
    have h := hYball (x := lcChart (ε*a,1,ε*c,ρ₁) S)
      (lt_of_lt_of_le hcS ((min_le_right _ _)))
    rw [Real.dist_eq] at h
    have := (abs_lt.mp h).1
    linarith
  have hxE : 0 < lcAlignedImagCoordinate (lcChart (ε*a,1,ε*c,ρ₁) S) := by
    have h := hEball (x := lcChart (ε*a,1,ε*c,ρ₁) S)
      (lt_of_lt_of_le hcS ((min_le_left _ _).trans (min_le_right _ _)))
    rw [Real.dist_eq] at h
    have := (abs_lt.mp h).1
    linarith
  have hreal : 0 ≤ lcAlignedRealCoordinate (lcChart (ε*a,1,ε*c,ρ₁) S) / J :=
    div_nonneg (lcChart_real_nonneg (ε*a,1,ε*c,ρ₁) S hρ₁ hSne hxY hxE hang0) hJ.le
  obtain ⟨⟨Z, hZ0, hZsol⟩, huniq⟩ := hev _ hbS hbR J hJ.ne' hnorm hreal
  have hFE := huniq Z hZsol hZ0
  exact lcG_orbit_not_middle ha hc hε0 o hlam hω hst hdom harea hzero hρ₁ hSre hl hlr Z hZsol
    hZ0 hFE

end ACS4
