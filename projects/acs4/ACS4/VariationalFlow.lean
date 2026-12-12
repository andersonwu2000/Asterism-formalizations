import ACS4.ParameterizedFlow

noncomputable section
namespace ACS4
open scoped ContDiff NNReal
open Filter Topology

/-- The tangent equation includes variations of masses and spatial scale,
since these are coordinates of the augmented state. -/
def lcTangentField (z : LCParameterState × LCParameterState) :
    LCParameterState × LCParameterState :=
  (lcAugmentedField z.1, (fderiv ℝ lcAugmentedField z.1) z.2)

theorem contDiffAt_lcTangentField {z : LCParameterState × LCParameterState}
    (hz : LCAdmissible z.1) : ContDiffAt ℝ ∞ lcTangentField z := by
  have hf := contDiffAt_lcAugmentedField hz
  have hdf : ContDiffAt ℝ ∞ (fderiv ℝ lcAugmentedField) z.1 :=
    hf.fderiv_right (by simp)
  exact (hf.comp z contDiffAt_fst).prodMk
    ((hdf.comp z contDiffAt_fst).clm_apply contDiffAt_snd)

/-- Local solutions of the actual variational equation exist for every initial
variation, including at a regularized binary collision. This theorem does not
yet identify the variation with the derivative of a family of solutions. -/
theorem lc_local_variational_solution {z₀ : LCParameterState}
    (hz₀ : LCAdmissible z₀) (v₀ : LCParameterState) :
    ∃ ε > (0 : ℝ), ∃ γ v : ℝ → LCParameterState,
      γ 0 = z₀ ∧ v 0 = v₀ ∧
      ∀ t ∈ Set.Ioo (-ε) ε,
        HasDerivAt γ (lcAugmentedField (γ t)) t ∧
        HasDerivAt v ((fderiv ℝ lcAugmentedField (γ t)) (v t)) t := by
  have hf : ContDiffAt ℝ 1 lcTangentField (z₀,v₀) :=
    (contDiffAt_lcTangentField hz₀).of_le (by simp)
  obtain ⟨r,hr,ε,hε,h⟩ :=
    hf.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt 0
  obtain ⟨η,hinit,hη⟩ := h (z₀,v₀) (Metric.mem_closedBall_self hr.le)
  refine ⟨ε,hε,fun t => (η t).1,fun t => (η t).2,
    congrArg Prod.fst hinit,congrArg Prod.snd hinit,?_⟩
  intro t ht
  have ht' : t ∈ Set.Ioo (0-ε) (0+ε) := by simpa using ht
  exact ⟨(hη t ht').fst,(hη t ht').snd⟩

/-- The base trajectory in the tangent system is the same trajectory as any
given solution through the base point. Thus the auxiliary system does not
choose a different physical branch. -/
theorem lc_variational_base_unique {γ η : ℝ → LCParameterState}
    {v : ℝ → LCParameterState} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Ioo a b)
    (hadm : ∀ t ∈ Set.Ioo a b, LCAdmissible (γ t))
    (hγ : ∀ t ∈ Set.Ioo a b, HasDerivAt γ (lcAugmentedField (γ t)) t)
    (hη : ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun s => (η s,v s)) (lcTangentField (η t,v t)) t)
    (hinit : γ t₀ = η t₀) : Set.EqOn γ η (Set.Ioo a b) := by
  exact lc_augmented_solution_unique_on_interval γ η ht₀ hadm hγ
    (fun t ht => (hη t ht).fst) hinit

section ErrorEstimate
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Comparing an exact perturbed trajectory with the linear variation reduces
the error to the Taylor remainder of the vector field. The initial error and
the remainder are kept explicit, so the estimate can be used uniformly in
the mass and scale parameters. -/
theorem variational_error_bound (F : E → E) (A : ℝ → E →L[ℝ] E)
    (x y v : ℝ → E) (h : ℝ) {a b δ K ε : ℝ}
    (hx : ContinuousOn x (Set.Icc a b))
    (hy : ContinuousOn y (Set.Icc a b))
    (hv : ContinuousOn v (Set.Icc a b))
    (dx : ∀ t ∈ Set.Ico a b, HasDerivAt x (F (x t)) t)
    (dy : ∀ t ∈ Set.Ico a b, HasDerivAt y (F (y t)) t)
    (dv : ∀ t ∈ Set.Ico a b, HasDerivAt v (A t (v t)) t)
    (hinit : ‖y a-x a-h • v a‖ ≤ δ)
    (hA : ∀ t ∈ Set.Ico a b, ‖A t‖ ≤ K)
    (hrem : ∀ t ∈ Set.Ico a b, ‖F (y t)-F (x t)-A t (y t-x t)‖ ≤ ε) :
    ∀ t ∈ Set.Icc a b,
      ‖y t-x t-h • v t‖ ≤ gronwallBound δ K ε (t-a) := by
  apply norm_le_gronwallBound_of_norm_deriv_right_le
    ((hy.sub hx).sub (continuousOn_const.smul hv))
    (fun t ht => ((dy t ht).sub (dx t ht) |>.sub ((dv t ht).const_smul h)).hasDerivWithinAt)
    hinit
  intro t ht
  have heq : F (y t)-F (x t)-h • A t (v t) =
      A t (y t-x t-h • v t)+(F (y t)-F (x t)-A t (y t-x t)) := by
    simp only [map_sub, map_smul]
    abel
  rw [heq]
  calc
    _ ≤ ‖A t (y t-x t-h • v t)‖+‖F (y t)-F (x t)-A t (y t-x t)‖ := norm_add_le _ _
    _ ≤ K*‖y t-x t-h • v t‖+ε := add_le_add
      ((A t).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right (hA t ht) (norm_nonneg _)))
      (hrem t ht)

/-- A uniform little-o Taylor remainder identifies the variational solution
with the derivative in the launch parameter. The hypotheses concern the
vector field and actual trajectories, rather than assuming the derivative
of the solution family. -/
theorem variational_parameter_derivative (F : E → E) (A : ℝ → E →L[ℝ] E)
    (X : ℝ → ℝ → E) (v : ℝ → E) (rem : ℝ → ℝ) {a b K t : ℝ}
    (ht : t ∈ Set.Icc a b)
    (hv : ContinuousOn v (Set.Icc a b))
    (dv : ∀ s ∈ Set.Ico a b, HasDerivAt v (A s (v s)) s)
    (hA : ∀ s ∈ Set.Ico a b, ‖A s‖ ≤ K)
    (hX₀ : ContinuousOn (X 0) (Set.Icc a b))
    (dX₀ : ∀ s ∈ Set.Ico a b, HasDerivAt (X 0) (F (X 0 s)) s)
    (hrem : Tendsto rem (𝓝 0) (𝓝 0))
    (hX : ∀ᶠ h in 𝓝 (0 : ℝ),
      ContinuousOn (X h) (Set.Icc a b) ∧
      (∀ s ∈ Set.Ico a b, HasDerivAt (X h) (F (X h s)) s) ∧
      X h a = X 0 a+h • v a ∧
      ∀ s ∈ Set.Ico a b,
        ‖F (X h s)-F (X 0 s)-A s (X h s-X 0 s)‖ ≤ |h| * rem h) :
    HasDerivAt (fun h => X h t) (v t) 0 := by
  rw [hasDerivAt_iff_tendsto]
  simp only [sub_zero]
  have hg : Tendsto (fun h => |gronwallBound 0 K (rem h) (t-a)|) (𝓝 0) (𝓝 0) := by
    have hc := (gronwallBound_continuous_ε 0 K (t-a)).continuousAt.tendsto.comp hrem
    simpa only [Function.comp_def, gronwallBound_ε0_δ0, abs_zero] using hc.abs
  refine squeeze_zero' (Eventually.of_forall (fun h => mul_nonneg (inv_nonneg.mpr (norm_nonneg h)) (norm_nonneg _))) ?_ hg
  filter_upwards [hX] with h hh
  by_cases hh0 : h = 0
  · simp [hh0]
  have hb := variational_error_bound F A (X 0) (X h) v h (δ := 0) hX₀ hh.1 hv dX₀ hh.2.1 dv
    (by rw [hh.2.2.1]; simp) hA hh.2.2.2 t ht
  have hscale : gronwallBound 0 K (|h| * rem h) (t-a) =
      |h| * gronwallBound 0 K (rem h) (t-a) := by
    unfold gronwallBound
    split_ifs <;> ring
  rw [hscale] at hb
  calc
    ‖h‖⁻¹*‖X h t-X 0 t-h • v t‖ ≤ ‖h‖⁻¹*(|h| * gronwallBound 0 K (rem h) (t-a)) :=
      mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (norm_nonneg _))
    _ = gronwallBound 0 K (rem h) (t-a) := by
      rw [Real.norm_eq_abs, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh0), one_mul]
    _ ≤ |gronwallBound 0 K (rem h) (t-a)| := le_abs_self _

/-- A two-point linearization at a nearby reference point. Unlike separate
Taylor remainders at x and y, the error retains the factor norm(y-x), which
is essential when the transverse difference is much smaller than the
distance to the reference trajectory. -/
theorem two_point_remainder_of_lipschitz_derivative (F : E → E)
    {S : Set E} (hS : Convex ℝ S) {L : ℝ≥0}
    (hF : ∀ z ∈ S, DifferentiableAt ℝ F z)
    (hD : LipschitzOnWith L (fderiv ℝ F) S) {x y q : E} {ρ : ℝ}
    (hx : x ∈ S) (hy : y ∈ S) (hq : q ∈ S)
    (hxρ : x ∈ Metric.closedBall q ρ) (hyρ : y ∈ Metric.closedBall q ρ) :
    ‖F y-F x-(fderiv ℝ F q) (y-x)‖ ≤ (L*ρ)*‖y-x‖ := by
  have hseg := hS.segment_subset hx hy
  have hball := (convex_closedBall q ρ).segment_subset hxρ hyρ
  have hd : ∀ z ∈ segment ℝ x y,
      HasFDerivWithinAt (fun u => F u-(fderiv ℝ F q) u)
        (fderiv ℝ F z-fderiv ℝ F q) (segment ℝ x y) z := by
    intro z hz
    exact ((hF z (hseg hz)).hasFDerivAt.sub (fderiv ℝ F q).hasFDerivAt).hasFDerivWithinAt
  have hb : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ F z-fderiv ℝ F q‖ ≤ L*ρ := by
    intro z hz
    have h := hD.dist_le_mul z (hseg hz) q hq
    rw [dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hball hz) L.coe_nonneg)
  have h := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le hd hb
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  have heq : (F y-(fderiv ℝ F q) y)-(F x-(fderiv ℝ F q) x) =
      F y-F x-(fderiv ℝ F q) (y-x) := by rw [map_sub]; abel
  simpa only [heq] using h

/-- Stability of an approximate linear response with a relative residual.
This applies to a divided difference of two exact trajectories without
assuming that the flow is already differentiable in its initial datum. -/
theorem relative_variational_error_bound (A : ℝ → E →L[ℝ] E)
    (Y dY v : ℝ → E) {a b K η B δ : ℝ}
    (hη : 0 ≤ η) (hY : ContinuousOn Y (Set.Icc a b))
    (hv : ContinuousOn v (Set.Icc a b))
    (dYeq : ∀ t ∈ Set.Ico a b, HasDerivAt Y (dY t) t)
    (dveq : ∀ t ∈ Set.Ico a b, HasDerivAt v (A t (v t)) t)
    (hA : ∀ t ∈ Set.Ico a b, ‖A t‖ ≤ K)
    (hB : ∀ t ∈ Set.Ico a b, ‖v t‖ ≤ B)
    (hres : ∀ t ∈ Set.Ico a b, ‖dY t-A t (Y t)‖ ≤ η*‖Y t‖)
    (hinit : ‖Y a-v a‖ ≤ δ) :
    ∀ t ∈ Set.Icc a b, ‖Y t-v t‖ ≤ gronwallBound δ (K+η) (η*B) (t-a) := by
  apply norm_le_gronwallBound_of_norm_deriv_right_le
    (hY.sub hv) (fun t ht => ((dYeq t ht).sub (dveq t ht)).hasDerivWithinAt) hinit
  intro t ht
  have hdecomp : dY t-A t (v t) = (dY t-A t (Y t))+A t (Y t-v t) := by
    rw [map_sub]; abel
  have hnorm : ‖Y t‖ ≤ ‖Y t-v t‖+B := by
    calc
      ‖Y t‖ = ‖(Y t-v t)+v t‖ := by congr 1; abel
      _ ≤ ‖Y t-v t‖+‖v t‖ := norm_add_le _ _
      _ ≤ ‖Y t-v t‖+B := add_le_add (le_refl _) (hB t ht)
  calc
    ‖dY t-A t (v t)‖ ≤ ‖dY t-A t (Y t)‖+‖A t (Y t-v t)‖ := by
      rw [hdecomp]; exact norm_add_le _ _
    _ ≤ η*‖Y t‖+K*‖Y t-v t‖ := add_le_add (hres t ht)
      ((A t).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right (hA t ht) (norm_nonneg _)))
    _ ≤ η*(‖Y t-v t‖+B)+K*‖Y t-v t‖ :=
      add_le_add (mul_le_mul_of_nonneg_left hnorm hη) (le_refl _)
    _ = (K+η)*‖Y t-v t‖+η*B := by ring

/-- Dividing a two-point remainder preserves its relative bound, even when
the divisor is much smaller than the distance to the reference point. -/
theorem scaled_two_point_remainder (F : E → E)
    {S : Set E} (hS : Convex ℝ S) {L : ℝ≥0}
    (hF : ∀ z ∈ S, DifferentiableAt ℝ F z)
    (hD : LipschitzOnWith L (fderiv ℝ F) S) {x y q : E} {ρ : ℝ}
    (hx : x ∈ S) (hy : y ∈ S) (hq : q ∈ S)
    (hxρ : x ∈ Metric.closedBall q ρ) (hyρ : y ∈ Metric.closedBall q ρ)
    (c : ℝ) :
    ‖c • (F y-F x)-(fderiv ℝ F q) (c • (y-x))‖ ≤
      (L*ρ)*‖c • (y-x)‖ := by
  rw [map_smul, ← smul_sub, norm_smul, norm_smul]
  calc
    _ ≤ ‖c‖*((L*ρ)*‖y-x‖) := mul_le_mul_of_nonneg_left
      (two_point_remainder_of_lipschitz_derivative F hS hF hD hx hy hq hxρ hyρ)
      (norm_nonneg c)
    _ = _ := by ring

/-- A normalized difference of exact trajectories follows the reference
variational equation with a controlled error. No differentiability of the
flow in its initial value or comparison between small parameters is assumed. -/
theorem exact_trajectory_secant_bound (F : E → E)
    (S : ℝ → Set E) (q x y v : ℝ → E) (c : ℝ)
    {a b K ρ B δ : ℝ} {L : ℝ≥0} (hρ : 0 ≤ ρ)
    (hS : ∀ t ∈ Set.Ico a b, Convex ℝ (S t))
    (hF : ∀ t ∈ Set.Ico a b, ∀ z ∈ S t, DifferentiableAt ℝ F z)
    (hD : ∀ t ∈ Set.Ico a b, LipschitzOnWith L (fderiv ℝ F) (S t))
    (hx : ContinuousOn x (Set.Icc a b))
    (hy : ContinuousOn y (Set.Icc a b))
    (hv : ContinuousOn v (Set.Icc a b))
    (dx : ∀ t ∈ Set.Ico a b, HasDerivAt x (F (x t)) t)
    (dy : ∀ t ∈ Set.Ico a b, HasDerivAt y (F (y t)) t)
    (dv : ∀ t ∈ Set.Ico a b,
      HasDerivAt v ((fderiv ℝ F (q t)) (v t)) t)
    (hA : ∀ t ∈ Set.Ico a b, ‖fderiv ℝ F (q t)‖ ≤ K)
    (hB : ∀ t ∈ Set.Ico a b, ‖v t‖ ≤ B)
    (hnear : ∀ t ∈ Set.Ico a b,
      x t ∈ S t ∧ y t ∈ S t ∧ q t ∈ S t ∧
      x t ∈ Metric.closedBall (q t) ρ ∧ y t ∈ Metric.closedBall (q t) ρ)
    (hinit : ‖c • (y a-x a)-v a‖ ≤ δ) :
    ∀ t ∈ Set.Icc a b, ‖c • (y t-x t)-v t‖ ≤
      gronwallBound δ (K+L*ρ) (L*ρ*B) (t-a) := by
  apply relative_variational_error_bound (fun t => fderiv ℝ F (q t))
    (fun t => c • (y t-x t)) (fun t => c • (F (y t)-F (x t))) v
    (mul_nonneg L.coe_nonneg hρ) (continuousOn_const.smul (hy.sub hx)) hv
    (fun t ht => ((dy t ht).sub (dx t ht)).const_smul c) dv hA hB
    ?_ hinit
  intro t ht
  obtain ⟨hxt,hyt,hqt,hxρ,hyρ⟩ := hnear t ht
  exact scaled_two_point_remainder F (hS t ht) (hF t ht) (hD t ht)
    hxt hyt hqt hxρ hyρ c

theorem quadratic_remainder_of_lipschitz_derivative (F : E → E)
    {S : Set E} (hS : Convex ℝ S) {L : ℝ≥0}
    (hF : ∀ z ∈ S, DifferentiableAt ℝ F z)
    (hD : LipschitzOnWith L (fderiv ℝ F) S) {x y : E}
    (hx : x ∈ S) (hy : y ∈ S) :
    ‖F y-F x-(fderiv ℝ F x) (y-x)‖ ≤ L*‖y-x‖^2 := by
  have hseg := hS.segment_subset hx hy
  have hball : segment ℝ x y ⊆ Metric.closedBall x ‖y-x‖ :=
    (convex_closedBall x ‖y-x‖).segment_subset
      (Metric.mem_closedBall_self (norm_nonneg _)) (by simp [Metric.mem_closedBall, dist_eq_norm])
  have hd : ∀ z ∈ segment ℝ x y,
      HasFDerivWithinAt (fun u => F u-(fderiv ℝ F x) u)
        (fderiv ℝ F z-fderiv ℝ F x) (segment ℝ x y) z := by
    intro z hz
    exact ((hF z (hseg hz)).hasFDerivAt.sub (fderiv ℝ F x).hasFDerivAt).hasFDerivWithinAt
  have hb : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ F z-fderiv ℝ F x‖ ≤ L*‖y-x‖ := by
    intro z hz
    have hh := hD.dist_le_mul z (hseg hz) x hx
    rw [dist_eq_norm,dist_eq_norm] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (by simpa [Metric.mem_closedBall,dist_eq_norm] using hball hz) L.coe_nonneg)
  have h := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le hd hb
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  have heq : (F y-(fderiv ℝ F x) y)-(F x-(fderiv ℝ F x) x) =
      F y-F x-(fderiv ℝ F x) (y-x) := by rw [map_sub]; abel
  simpa only [heq, pow_two, mul_assoc] using h

/-- Lipschitz dependence of exact trajectories and a Lipschitz derivative of
the field suffice to identify the parameter derivative. In particular no
parameter differentiability of the flow is assumed here. -/
theorem parameter_derivative_of_lipschitz_flow (F : E → E) {S : Set E}
    (hS : Convex ℝ S) {L : ℝ≥0}
    (hF : ∀ z ∈ S, DifferentiableAt ℝ F z)
    (hD : LipschitzOnWith L (fderiv ℝ F) S)
    (X : ℝ → ℝ → E) (v : ℝ → E) {a b K C t : ℝ}
    (ht : t ∈ Set.Icc a b)
    (hv : ContinuousOn v (Set.Icc a b))
    (dv : ∀ s ∈ Set.Ico a b, HasDerivAt v ((fderiv ℝ F (X 0 s)) (v s)) s)
    (hA : ∀ s ∈ Set.Ico a b, ‖fderiv ℝ F (X 0 s)‖ ≤ K)
    (hX₀ : ContinuousOn (X 0) (Set.Icc a b))
    (dX₀ : ∀ s ∈ Set.Ico a b, HasDerivAt (X 0) (F (X 0 s)) s)
    (hbase : ∀ s ∈ Set.Ico a b, X 0 s ∈ S)
    (hX : ∀ᶠ h in 𝓝 (0 : ℝ),
      ContinuousOn (X h) (Set.Icc a b) ∧
      (∀ s ∈ Set.Ico a b, HasDerivAt (X h) (F (X h s)) s) ∧
      X h a = X 0 a+h • v a ∧
      ∀ s ∈ Set.Ico a b, X h s ∈ S ∧ ‖X h s-X 0 s‖ ≤ C*|h|) :
    HasDerivAt (fun h => X h t) (v t) 0 := by
  apply variational_parameter_derivative F (fun s => fderiv ℝ F (X 0 s)) X v
    (fun h => (L : ℝ)*C^2*|h|) ht hv dv hA hX₀ dX₀
  · have hlim := (continuous_id.abs.const_mul ((L : ℝ)*C^2)).tendsto (0 : ℝ)
    simpa using hlim
  · filter_upwards [hX] with h hh
    refine ⟨hh.1,hh.2.1,hh.2.2.1,?_⟩
    intro s hs
    have hb := quadratic_remainder_of_lipschitz_derivative F hS hF hD
      (hbase s hs) (hh.2.2.2 s hs).1
    calc
      _ ≤ (L : ℝ)*‖X h s-X 0 s‖^2 := hb
      _ ≤ (L : ℝ)*(C*|h|)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hh.2.2.2 s hs).2 2) L.coe_nonneg
      _ = |h| * ((L : ℝ)*C^2*|h|) := by ring

/-- Uniqueness for the linear variational equation on a compact time
interval. This identifies responses obtained from different local flow
constructions once their base trajectory and initial response agree. -/
theorem linear_variational_unique (A : ℝ → E →L[ℝ] E) (v w : ℝ → E)
    {a b K : ℝ} (hv : ContinuousOn v (Set.Icc a b))
    (hw : ContinuousOn w (Set.Icc a b))
    (dv : ∀ t ∈ Set.Ico a b, HasDerivAt v (A t (v t)) t)
    (dw : ∀ t ∈ Set.Ico a b, HasDerivAt w (A t (w t)) t)
    (hA : ∀ t ∈ Set.Ico a b, ‖A t‖ ≤ K) (hinit : v a = w a) :
    Set.EqOn v w (Set.Icc a b) := by
  have hb := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) (K := K) (ε := 0)
    (hv.sub hw)
    (fun t ht => ((dv t ht).sub (dw t ht)).hasDerivWithinAt)
    (by simp [hinit]) (fun t ht => show ‖A t (v t)-A t (w t)‖ ≤ K*‖v t-w t‖+0 from by
      rw [← map_sub,add_zero]
      exact (A t).le_opNorm (v t-w t) |>.trans
        (mul_le_mul_of_nonneg_right (hA t ht) (norm_nonneg _)))
  intro t ht
  have hzero := hb t ht
  simpa only [gronwallBound_ε0_δ0,Pi.sub_apply,norm_le_zero_iff,sub_eq_zero] using hzero

/-- A common flow and its continuous variational response determine the
initial-data derivative at every interior initial point. -/
theorem common_flow_directional_derivative (F : E → E) {U S : Set E}
    (hU : IsOpen U) (hS : Convex ℝ S) {L M : ℝ≥0}
    (hF : ∀ z ∈ S, DifferentiableAt ℝ F z)
    (hD : LipschitzOnWith M (fderiv ℝ F) S)
    (Φ V : E → ℝ → E) (v₀ : E) {T : ℝ}
    (hΦ : ∀ z ∈ U, Φ z 0 = z ∧ ContinuousOn (Φ z) (Set.Icc 0 T) ∧
      ∀ t ∈ Set.Icc 0 T, Φ z t ∈ S ∧ HasDerivAt (Φ z) (F (Φ z t)) t)
    (hLip : ∀ t ∈ Set.Icc 0 T, LipschitzOnWith L (fun z => Φ z t) U)
    (hV : ∀ z ∈ U, V z 0 = v₀ ∧ ContinuousOn (V z) (Set.Icc 0 T) ∧
      ∀ t ∈ Set.Ico 0 T, HasDerivAt (V z) ((fderiv ℝ F (Φ z t)) (V z t)) t)
    {z : E} (hz : z ∈ U) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivAt (fun h : ℝ => Φ (z+h • v₀) t) (V z t) 0 := by
  have hA : ContinuousOn (fun s => fderiv ℝ F (Φ z s)) (Set.Icc 0 T) :=
    hD.continuousOn.comp (hΦ z hz).2.1 (fun s hs => ((hΦ z hz).2.2 s hs).1)
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  have hnear : ∀ᶠ h in 𝓝 (0 : ℝ), z+h • v₀ ∈ U := by
    have hc : ContinuousAt (fun h : ℝ => z+h • v₀) 0 := by fun_prop
    exact hc (by simpa only [zero_smul,add_zero] using hU.mem_nhds hz)
  apply parameter_derivative_of_lipschitz_flow F hS hF hD
    (fun h s => Φ (z+h • v₀) s) (V z) (K := K) (C := (L : ℝ)*‖v₀‖) ht
    (hV z hz).2.1
  · simpa only [zero_smul,add_zero] using (hV z hz).2.2
  · simpa only [zero_smul,add_zero] using
      (fun s (hs : s ∈ Set.Ico 0 T) => hK s (Set.Ico_subset_Icc_self hs))
  · simpa only [zero_smul,add_zero] using (hΦ z hz).2.1
  · simpa only [zero_smul,add_zero] using
      (fun s (hs : s ∈ Set.Ico 0 T) => ((hΦ z hz).2.2 s (Set.Ico_subset_Icc_self hs)).2)
  · simpa only [zero_smul,add_zero] using
      (fun s (hs : s ∈ Set.Ico 0 T) => ((hΦ z hz).2.2 s (Set.Ico_subset_Icc_self hs)).1)
  · filter_upwards [hnear] with h hh
    refine ⟨(hΦ _ hh).2.1,
      fun s hs => ((hΦ _ hh).2.2 s (Set.Ico_subset_Icc_self hs)).2,?_,?_⟩
    · simp only [(hΦ _ hh).1,zero_smul,add_zero,(hΦ z hz).1,(hV z hz).1]
    · intro s hs
      have hsi := Set.Ico_subset_Icc_self hs
      refine ⟨((hΦ _ hh).2.2 s hsi).1,?_⟩
      have hd := (hLip s hsi).dist_le_mul (z+h • v₀) hh z hz
      simpa only [zero_smul,add_zero,dist_eq_norm,add_sub_cancel_left,norm_smul,
        Real.norm_eq_abs,mul_assoc,mul_comm,mul_left_comm] using hd

end ErrorEstimate

/-- Every admissible LC state has a common neighborhood on which the actual
vector field has a quadratic Taylor remainder. The neighborhood includes
variations of the mass and scale parameters, and may be centered at Z = 0. -/
theorem lc_local_quadratic_remainder {z₀ : LCParameterState}
    (hz₀ : LCAdmissible z₀) :
    ∃ r > (0 : ℝ), ∃ L : ℝ≥0,
      (∀ z ∈ Metric.ball z₀ r, LCAdmissible z) ∧
      LipschitzOnWith L (fderiv ℝ lcAugmentedField) (Metric.ball z₀ r) ∧
      ∀ x ∈ Metric.ball z₀ r, ∀ y ∈ Metric.ball z₀ r,
        ‖lcAugmentedField y-lcAugmentedField x-(fderiv ℝ lcAugmentedField x) (y-x)‖
          ≤ L*‖y-x‖^2 := by
  have hdf : ContDiffAt ℝ 1 (fderiv ℝ lcAugmentedField) z₀ :=
    (contDiffAt_lcAugmentedField hz₀).fderiv_right (by simp)
  obtain ⟨L,S,hS,hL⟩ := hdf.exists_lipschitzOnWith
  have hn := inter_mem hS (isOpen_lcAdmissible.mem_nhds hz₀)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hn
  have hadm : ∀ z ∈ Metric.ball z₀ r, LCAdmissible z := fun z hz => (hball hz).2
  have hLip := hL.mono (fun z hz => (hball hz).1)
  refine ⟨r,hr,L,hadm,hLip,?_⟩
  intro x hx y hy
  exact quadratic_remainder_of_lipschitz_derivative lcAugmentedField (convex_ball z₀ r)
    (fun z hz => (contDiffAt_lcAugmentedField (hadm z hz)).differentiableAt (by simp))
    hLip hx hy

/-- The augmented LC flow has one Lipschitz constant for all initial data
in a common ball and all times in a common closed interval. -/
theorem lc_augmented_lipschitz_flow {z₀ : LCParameterState}
    (hz₀ : LCAdmissible z₀) :
    ∃ r > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ L : ℝ≥0,
      ∃ Φ : LCParameterState → ℝ → LCParameterState,
      (∀ z ∈ Metric.closedBall z₀ r, Φ z 0 = z ∧
        ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt (Φ z) (lcAugmentedField (Φ z t)) t) ∧
      (∀ t ∈ Set.Icc (-ε) ε, LipschitzOnWith L (fun z => Φ z t) (Metric.closedBall z₀ r)) ∧
      ContinuousOn (Function.uncurry Φ) (Metric.closedBall z₀ r ×ˢ Set.Icc (-ε) ε) := by
  have hf : ContDiffAt ℝ 1 lcAugmentedField z₀ :=
    (contDiffAt_lcAugmentedField hz₀).of_le (by simp)
  obtain ⟨ε,hε,A,r,L,K,hr,hpl⟩ := IsPicardLindelof.of_contDiffAt_one hf
  obtain ⟨Φ,hΦ,L',hLip⟩ :=
    (hpl 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith
  have hcont : ContinuousOn (Function.uncurry Φ)
      (Metric.closedBall z₀ (r : ℝ) ×ˢ Set.Icc (0-ε) (0+ε)) := by
    apply continuousOn_prod_of_continuousOn_lipschitzOnWith _ L' _ hLip
    exact fun z hz => HasDerivWithinAt.continuousOn (hΦ z hz).2
  refine ⟨r,by exact_mod_cast hr,ε,hε,L',Φ,?_,?_,?_⟩
  · intro z hz
    refine ⟨(hΦ z hz).1,?_⟩
    intro t ht
    have ht' : t ∈ Set.Ioo (0-ε) (0+ε) := by simpa using ht
    exact ((hΦ z hz).2 t (Set.Ioo_subset_Icc_self ht')).hasDerivAt
      (Icc_mem_nhds ht'.1 ht'.2)
  · simpa using hLip
  · simpa using hcont

/-- Nearby trajectories remain in any prescribed neighborhood of the initial
state for a common time interval, retaining the initial-data Lipschitz bound. -/
theorem lc_lipschitz_flow_in_ball {z₀ : LCParameterState}
    (hz₀ : LCAdmissible z₀) {R : ℝ} (hR : 0 < R) :
    ∃ r > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ L : ℝ≥0,
      ∃ Φ : LCParameterState → ℝ → LCParameterState,
      (∀ z ∈ Metric.closedBall z₀ r, Φ z 0 = z ∧
        ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt (Φ z) (lcAugmentedField (Φ z t)) t) ∧
      (∀ t ∈ Set.Icc (-ε) ε, LipschitzOnWith L (fun z => Φ z t) (Metric.closedBall z₀ r)) ∧
      ContinuousOn (Function.uncurry Φ) (Metric.closedBall z₀ r ×ˢ Set.Icc (-ε) ε) ∧
      ∀ z ∈ Metric.closedBall z₀ r, ∀ t ∈ Set.Icc (-ε) ε, Φ z t ∈ Metric.ball z₀ R := by
  obtain ⟨r₀,hr₀,ε₀,hε₀,L,Φ,hflow,hLip,hcont⟩ := lc_augmented_lipschitz_flow hz₀
  have hc : ContinuousAt (Function.uncurry Φ) (z₀,0) :=
    hcont.continuousAt (prod_mem_nhds (Metric.closedBall_mem_nhds z₀ hr₀)
      (Icc_mem_nhds (by linarith) hε₀))
  have hinit := (hflow z₀ (Metric.mem_closedBall_self hr₀.le)).1
  have hn : (Function.uncurry Φ) ⁻¹' Metric.ball z₀ R ∈ 𝓝 (z₀,(0 : ℝ)) := by
    apply hc
    simpa only [Function.uncurry_apply_pair,hinit] using Metric.ball_mem_nhds z₀ hR
  obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.mp hn
  let r := min r₀ (δ/2)
  let ε := min ε₀ (δ/2)
  have hr : 0 < r := lt_min hr₀ (by linarith)
  have hε : 0 < ε := lt_min hε₀ (by linarith)
  have hrsub : Metric.closedBall z₀ r ⊆ Metric.closedBall z₀ r₀ :=
    Metric.closedBall_subset_closedBall (min_le_left _ _)
  have htsub : Set.Icc (-ε) ε ⊆ Set.Icc (-ε₀) ε₀ := by
    intro t ht
    have he : ε ≤ ε₀ := min_le_left _ _
    constructor <;> linarith [ht.1,ht.2]
  refine ⟨r,hr,ε,hε,L,Φ,?_,?_,hcont.mono (Set.prod_mono hrsub htsub),?_⟩
  · intro z hz
    refine ⟨(hflow z (hrsub hz)).1,?_⟩
    intro t ht
    apply (hflow z (hrsub hz)).2 t
    have he : ε ≤ ε₀ := min_le_left _ _
    constructor <;> linarith [ht.1,ht.2]
  · intro t ht
    exact (hLip t (htsub ht)).mono hrsub
  · intro z hz t ht
    apply @hδsub (z,t)
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    have hrδ : r ≤ δ/2 := min_le_right _ _
    have heδ : ε ≤ δ/2 := min_le_right _ _
    refine ⟨lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (by linarith),?_⟩
    rw [Real.dist_eq,sub_zero,abs_lt]
    constructor <;> linarith [ht.1,ht.2]

set_option maxHeartbeats 400000 in
/-- Actual LC solutions are differentiable along every affine variation of
the initial augmented state, on a common forward time interval. -/
theorem lc_affine_initial_derivative {z₀ : LCParameterState}
    (hz₀ : LCAdmissible z₀) (v₀ : LCParameterState) :
    ∃ T > (0 : ℝ), ∃ X : ℝ → ℝ → LCParameterState, ∃ v : ℝ → LCParameterState,
      v 0 = v₀ ∧
      (∀ᶠ h in 𝓝 (0 : ℝ), X h 0 = z₀+h • v₀ ∧
        ∀ t ∈ Set.Icc 0 T, HasDerivAt (X h) (lcAugmentedField (X h t)) t) ∧
      ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun h => X h t) (v t) 0 ∧
        HasDerivAt v ((fderiv ℝ lcAugmentedField (X 0 t)) (v t)) t := by
  obtain ⟨R,hR,M,hadm,hD,_⟩ := lc_local_quadratic_remainder hz₀
  obtain ⟨r,hr,ε,hε,L,Φ,hflow,hLip,hcont,hstay⟩ := lc_lipschitz_flow_in_ball hz₀ hR
  obtain ⟨η,hη,γ,v,hγ0,hv0,hvar⟩ := lc_local_variational_solution hz₀ v₀
  let d := min ε η
  have hd : 0 < d := lt_min hε hη
  let T := d/2
  have hT : 0 < T := by dsimp [T]; positivity
  have hTlt : T < d := by dsimp [T]; linarith
  have hde : d ≤ ε := min_le_left _ _
  have hdn : d ≤ η := min_le_right _ _
  have hb : z₀ ∈ Metric.closedBall z₀ r := Metric.mem_closedBall_self hr.le
  have he : ∀ t ∈ Set.Ioo (-d) d, t ∈ Set.Ioo (-ε) ε := by
    intro t ht; constructor <;> linarith [ht.1,ht.2]
  have hn : ∀ t ∈ Set.Ioo (-d) d, t ∈ Set.Ioo (-η) η := by
    intro t ht; constructor <;> linarith [ht.1,ht.2]
  have hi : ∀ t ∈ Set.Icc 0 T, t ∈ Set.Ioo (-d) d := by
    intro t ht; constructor <;> linarith [ht.1,ht.2]
  have heq := lc_augmented_solution_unique_on_interval (Φ z₀) γ
    (show (0 : ℝ) ∈ Set.Ioo (-d) d by constructor <;> linarith)
    (fun t ht => hadm _ (hstay z₀ hb t (Set.Ioo_subset_Icc_self (he t ht))))
    (fun t ht => (hflow z₀ hb).2 t (he t ht))
    (fun t ht => (hvar t (hn t ht)).1)
    (by rw [(hflow z₀ hb).1,hγ0])
  let X := fun (h t : ℝ) => Φ (z₀+h • v₀) t
  have hnear : ∀ᶠ h in 𝓝 (0 : ℝ), z₀+h • v₀ ∈ Metric.closedBall z₀ r := by
    have hc : ContinuousAt (fun h : ℝ => z₀+h • v₀) 0 := by fun_prop
    exact hc (by simpa only [zero_smul,add_zero] using Metric.closedBall_mem_nhds z₀ hr)
  have hX0 : ∀ t, X 0 t = Φ z₀ t := by intro t; simp [X]
  have dX : ∀ h, z₀+h • v₀ ∈ Metric.closedBall z₀ r →
      ∀ t ∈ Set.Icc 0 T, HasDerivAt (X h) (lcAugmentedField (X h t)) t := by
    intro h hh t ht
    exact (hflow _ hh).2 t (he t (hi t ht))
  have hdv : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt v ((fderiv ℝ lcAugmentedField (X 0 t)) (v t)) t := by
    intro t ht
    rw [hX0 t,heq (hi t ht)]
    exact (hvar t (hn t (hi t ht))).2
  refine ⟨T,hT,X,v,hv0,?_,?_⟩
  · filter_upwards [hnear] with h hh
    exact ⟨(hflow _ hh).1,dX h hh⟩
  · intro t ht
    refine ⟨?_,hdv t ht⟩
    apply parameter_derivative_of_lipschitz_flow lcAugmentedField (convex_ball z₀ R)
      (fun z hz => (contDiffAt_lcAugmentedField (hadm z hz)).differentiableAt (by simp))
      hD X v (K := (M : ℝ)*R+‖fderiv ℝ lcAugmentedField z₀‖)
      (C := (L : ℝ)*‖v₀‖) ht
      (fun s hs => (hdv s hs).continuousAt.continuousWithinAt)
      (fun s hs => hdv s (Set.Ico_subset_Icc_self hs))
    · intro s hs
      have hmem := hstay z₀ hb s (Set.Ioo_subset_Icc_self (he s (hi s (Set.Ico_subset_Icc_self hs))))
      have hh := hD.dist_le_mul (Φ z₀ s) hmem z₀ (Metric.mem_ball_self hR)
      rw [dist_eq_norm,dist_eq_norm] at hh
      rw [hX0 s]
      have hdist : ‖Φ z₀ s-z₀‖ ≤ R := by
        simpa only [dist_eq_norm] using (Metric.mem_ball.mp hmem).le
      have hmul : (M : ℝ)*‖Φ z₀ s-z₀‖ ≤ (M : ℝ)*R :=
        mul_le_mul_of_nonneg_left hdist M.coe_nonneg
      have hbound : ‖fderiv ℝ lcAugmentedField (Φ z₀ s)-fderiv ℝ lcAugmentedField z₀‖ ≤
          (M : ℝ)*R := hh.trans hmul
      calc
        ‖fderiv ℝ lcAugmentedField (Φ z₀ s)‖ ≤
            ‖fderiv ℝ lcAugmentedField (Φ z₀ s)-fderiv ℝ lcAugmentedField z₀‖+
            ‖fderiv ℝ lcAugmentedField z₀‖ :=
          norm_le_norm_sub_add (fderiv ℝ lcAugmentedField (Φ z₀ s)) (fderiv ℝ lcAugmentedField z₀)
        _ ≤ (M : ℝ)*R+‖fderiv ℝ lcAugmentedField z₀‖ :=
          add_le_add hbound (le_refl ‖fderiv ℝ lcAugmentedField z₀‖)
    · exact fun s hs => (dX 0 (by simpa using hb) s hs).continuousAt.continuousWithinAt
    · exact fun s hs => dX 0 (by simpa using hb) s (Set.Ico_subset_Icc_self hs)
    · intro s hs
      rw [hX0 s]
      exact hstay z₀ hb s (Set.Ioo_subset_Icc_self (he s (hi s (Set.Ico_subset_Icc_self hs))))
    · filter_upwards [hnear] with h hh
      refine ⟨fun s hs => (dX h hh s hs).continuousAt.continuousWithinAt,
        fun s hs => dX h hh s (Set.Ico_subset_Icc_self hs),?_,?_⟩
      · change Φ (z₀+h • v₀) 0 = Φ (z₀+(0 : ℝ) • v₀) 0+h • v 0
        simp only [(hflow _ hh).1,zero_smul,add_zero,(hflow z₀ hb).1,hv0]
      · intro s hs
        have hsi := Set.Ioo_subset_Icc_self (he s (hi s (Set.Ico_subset_Icc_self hs)))
        refine ⟨hstay _ hh s hsi,?_⟩
        have hdist := (hLip s hsi).dist_le_mul (z₀+h • v₀) hh z₀ hb
        simpa [X,dist_eq_norm,norm_smul,Real.norm_eq_abs,mul_assoc,mul_comm,mul_left_comm] using hdist

/-- The solution of the tangent system depends continuously, with one common
Lipschitz bound, on both the base datum and its initial variation. -/
theorem lc_joint_variational_flow {z₀ : LCParameterState}
    (hz₀ : LCAdmissible z₀) (v₀ : LCParameterState) :
    ∃ r > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ L : ℝ≥0,
      ∃ Ψ : (LCParameterState × LCParameterState) → ℝ →
          LCParameterState × LCParameterState,
      (∀ z ∈ Metric.closedBall (z₀,v₀) r, Ψ z 0 = z ∧
        ∀ t ∈ Set.Ioo (-ε) ε,
          HasDerivAt (fun s => (Ψ z s).1) (lcAugmentedField (Ψ z t).1) t ∧
          HasDerivAt (fun s => (Ψ z s).2)
            ((fderiv ℝ lcAugmentedField (Ψ z t).1) (Ψ z t).2) t) ∧
      (∀ t ∈ Set.Icc (-ε) ε,
        LipschitzOnWith L (fun z => Ψ z t) (Metric.closedBall (z₀,v₀) r)) ∧
      ContinuousOn (Function.uncurry Ψ)
        (Metric.closedBall (z₀,v₀) r ×ˢ Set.Icc (-ε) ε) := by
  have hf : ContDiffAt ℝ 1 lcTangentField (z₀,v₀) :=
    (contDiffAt_lcTangentField hz₀).of_le (by simp)
  obtain ⟨ε,hε,A,r,L,K,hr,hpl⟩ := IsPicardLindelof.of_contDiffAt_one hf
  obtain ⟨Ψ,hΨ,L',hLip⟩ :=
    (hpl 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith
  have hcont : ContinuousOn (Function.uncurry Ψ)
      (Metric.closedBall (z₀,v₀) (r : ℝ) ×ˢ Set.Icc (0-ε) (0+ε)) := by
    apply continuousOn_prod_of_continuousOn_lipschitzOnWith _ L' _ hLip
    exact fun z hz => HasDerivWithinAt.continuousOn (hΨ z hz).2
  refine ⟨r,by exact_mod_cast hr,ε,hε,L',Ψ,?_,?_,?_⟩
  · intro z hz
    refine ⟨(hΨ z hz).1,?_⟩
    intro t ht
    have ht' : t ∈ Set.Ioo (0-ε) (0+ε) := by simpa using ht
    have hd := ((hΨ z hz).2 t (Set.Ioo_subset_Icc_self ht')).hasDerivAt
      (Icc_mem_nhds ht'.1 ht'.2)
    exact ⟨hd.fst,hd.snd⟩
  · simpa using hLip
  · simpa using hcont

/-- Uniqueness of LC variational responses needs only an admissible continuous
base curve; the coefficient bound follows from compactness of the interval. -/
theorem lc_variational_unique (γ v w : ℝ → LCParameterState) {a b : ℝ}
    (hγ : ContinuousOn γ (Set.Icc a b))
    (hadm : ∀ t ∈ Set.Icc a b, LCAdmissible (γ t))
    (hv : ContinuousOn v (Set.Icc a b)) (hw : ContinuousOn w (Set.Icc a b))
    (dv : ∀ t ∈ Set.Ico a b,
      HasDerivAt v ((fderiv ℝ lcAugmentedField (γ t)) (v t)) t)
    (dw : ∀ t ∈ Set.Ico a b,
      HasDerivAt w ((fderiv ℝ lcAugmentedField (γ t)) (w t)) t)
    (hinit : v a = w a) : Set.EqOn v w (Set.Icc a b) := by
  have hD : ContinuousOn (fderiv ℝ lcAugmentedField) {z | LCAdmissible z} := by
    intro z hz
    exact ((contDiffAt_lcAugmentedField hz).continuousAt_fderiv (by simp)).continuousWithinAt
  have hA : ContinuousOn (fun t => fderiv ℝ lcAugmentedField (γ t)) (Set.Icc a b) :=
    hD.comp hγ hadm
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  exact linear_variational_unique (fun t => fderiv ℝ lcAugmentedField (γ t)) v w hv hw dv dw
    (fun t ht => hK t (Set.Ico_subset_Icc_self ht)) hinit

/-- For a fixed initial direction, the actual initial-data derivative is
jointly continuous in the base datum and time on one common local domain. -/
theorem lc_continuous_directional_response {z₀ : LCParameterState}
    (hz₀ : LCAdmissible z₀) (v₀ : LCParameterState) :
    ∃ r > (0 : ℝ), ∃ T > (0 : ℝ), ∃ L : ℝ≥0, ∃ Φ V : LCParameterState → ℝ → LCParameterState,
      (∀ t ∈ Set.Icc 0 T, LipschitzOnWith L (fun z => Φ z t) (Metric.ball z₀ r)) ∧
      ContinuousOn (Function.uncurry Φ) (Metric.ball z₀ r ×ˢ Set.Icc 0 T) ∧
      ContinuousOn (Function.uncurry V) (Metric.ball z₀ r ×ˢ Set.Icc 0 T) ∧
      ContinuousOn (fun zt => (fderiv ℝ lcAugmentedField (Φ zt.1 zt.2)) (V zt.1 zt.2))
        (Metric.ball z₀ r ×ˢ Set.Icc 0 T) ∧
      ∀ z ∈ Metric.ball z₀ r, Φ z 0 = z ∧ V z 0 = v₀ ∧
        ∀ t ∈ Set.Icc 0 T,
          HasDerivAt (Φ z) (lcAugmentedField (Φ z t)) t ∧
          HasDerivAt (fun h : ℝ => Φ (z+h • v₀) t) (V z t) 0 ∧
          HasDerivAt (V z) ((fderiv ℝ lcAugmentedField (Φ z t)) (V z t)) t := by
  obtain ⟨R,hR,M,hadm,hD,_⟩ := lc_local_quadratic_remainder hz₀
  obtain ⟨r₀,hr₀,ε,hε,L,Ψ,hΨ,hLip,hcont⟩ := lc_joint_variational_flow hz₀ v₀
  have hb : (z₀,v₀) ∈ Metric.closedBall (z₀,v₀) r₀ := Metric.mem_closedBall_self hr₀.le
  have hc : ContinuousAt (fun qt => (Ψ qt.1 qt.2).1) ((z₀,v₀),0) :=
    (hcont.continuousAt (prod_mem_nhds (Metric.closedBall_mem_nhds _ hr₀)
      (Icc_mem_nhds (by linarith) hε))).fst
  have hi := congrArg Prod.fst (hΨ (z₀,v₀) hb).1
  have hn : (fun qt => (Ψ qt.1 qt.2).1) ⁻¹' Metric.ball z₀ R ∈ 𝓝 ((z₀,v₀),(0 : ℝ)) := by
    apply hc
    simpa only [hi] using Metric.ball_mem_nhds z₀ hR
  obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.mp hn
  let r := min r₀ (δ/2)
  let T := min ε (δ/2)/2
  have hr : 0 < r := lt_min hr₀ (by linarith)
  have hmin : 0 < min ε (δ/2) := lt_min hε (by linarith)
  have hT : 0 < T := by dsimp [T]; linarith
  have hTe : T < ε := by dsimp [T]; linarith [min_le_left ε (δ/2)]
  have hTδ : T < δ/2 := by dsimp [T]; linarith [min_le_right ε (δ/2)]
  have hpair : ∀ z ∈ Metric.ball z₀ r, (z,v₀) ∈ Metric.closedBall (z₀,v₀) r₀ := by
    intro z hz
    rw [Metric.mem_closedBall,Prod.dist_eq,dist_self,max_eq_left (dist_nonneg)]
    exact (Metric.mem_ball.mp hz).le.trans (min_le_left _ _)
  have htime : ∀ t ∈ Set.Icc 0 T, t ∈ Set.Ioo (-ε) ε := by
    intro t ht; constructor <;> linarith [ht.1,ht.2]
  let Φ := fun z t => (Ψ (z,v₀) t).1
  let V := fun z t => (Ψ (z,v₀) t).2
  have hstay : ∀ z ∈ Metric.ball z₀ r, ∀ t ∈ Set.Icc 0 T, Φ z t ∈ Metric.ball z₀ R := by
    intro z hz t ht
    apply @hδsub ((z,v₀),t)
    rw [Metric.mem_ball,Prod.dist_eq,Prod.dist_eq,dist_self,max_eq_left (dist_nonneg),max_lt_iff]
    refine ⟨lt_of_lt_of_le (Metric.mem_ball.mp hz) ?_,?_⟩
    · exact (min_le_right _ _).trans (by linarith)
    · rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
      linarith [ht.2]
  have hmap : Continuous (fun zt : LCParameterState × ℝ => ((zt.1,v₀),zt.2)) := by fun_prop
  have hsub : Set.MapsTo (fun zt : LCParameterState × ℝ => ((zt.1,v₀),zt.2))
      (Metric.ball z₀ r ×ˢ Set.Icc 0 T)
      (Metric.closedBall (z₀,v₀) r₀ ×ˢ Set.Icc (-ε) ε) := by
    intro zt hzt
    exact ⟨hpair _ hzt.1,Set.Ioo_subset_Icc_self (htime _ hzt.2)⟩
  have hjoint := hcont.comp hmap.continuousOn hsub
  have hbase : ∀ z ∈ Metric.ball z₀ r, Φ z 0 = z ∧
      ContinuousOn (Φ z) (Set.Icc 0 T) ∧ ∀ t ∈ Set.Icc 0 T,
      Φ z t ∈ Metric.ball z₀ R ∧ HasDerivAt (Φ z) (lcAugmentedField (Φ z t)) t := by
    intro z hz
    have hd := fun t ht => ((hΨ (z,v₀) (hpair z hz)).2 t (htime t ht)).1
    exact ⟨congrArg Prod.fst (hΨ (z,v₀) (hpair z hz)).1,
      fun t ht => (hd t ht).continuousAt.continuousWithinAt,
      fun t ht => ⟨hstay z hz t ht,hd t ht⟩⟩
  have hvar : ∀ z ∈ Metric.ball z₀ r, V z 0 = v₀ ∧
      ContinuousOn (V z) (Set.Icc 0 T) ∧ ∀ t ∈ Set.Ico 0 T,
      HasDerivAt (V z) ((fderiv ℝ lcAugmentedField (Φ z t)) (V z t)) t := by
    intro z hz
    have hd := fun t ht => ((hΨ (z,v₀) (hpair z hz)).2 t (htime t ht)).2
    exact ⟨congrArg Prod.snd (hΨ (z,v₀) (hpair z hz)).1,
      fun t ht => (hd t ht).continuousAt.continuousWithinAt,
      fun t ht => hd t (Set.Ico_subset_Icc_self ht)⟩
  have hBL : ∀ t ∈ Set.Icc 0 T, LipschitzOnWith L (fun z => Φ z t) (Metric.ball z₀ r) := by
    intro t ht
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hd := (hLip t (Set.Ioo_subset_Icc_self (htime t ht))).dist_le_mul
      (x,v₀) (hpair x hx) (y,v₀) (hpair y hy)
    rw [Prod.dist_eq (x := (x,v₀)) (y := (y,v₀)),dist_self,max_eq_left (dist_nonneg)] at hd
    rw [Prod.dist_eq] at hd
    exact (le_max_left _ _).trans hd
  have hdc : ContinuousOn (fun zt => fderiv ℝ lcAugmentedField (Φ zt.1 zt.2))
      (Metric.ball z₀ r ×ˢ Set.Icc 0 T) :=
    hD.continuousOn.comp hjoint.fst (fun zt hzt => hstay _ hzt.1 _ hzt.2)
  refine ⟨r,hr,T,hT,L,Φ,V,hBL,hjoint.fst,hjoint.snd,hdc.clm_apply hjoint.snd,?_⟩
  intro z hz
  refine ⟨(hbase z hz).1,(hvar z hz).1,?_⟩
  intro t ht
  refine ⟨((hbase z hz).2.2 t ht).2,?_,((hΨ (z,v₀) (hpair z hz)).2 t (htime t ht)).2⟩
  exact common_flow_directional_derivative lcAugmentedField Metric.isOpen_ball (convex_ball z₀ R)
    (fun z hz => (contDiffAt_lcAugmentedField (hadm z hz)).differentiableAt (by simp))
    hD Φ V v₀ hbase hBL hvar hz ht

/-- A common tangent flow for varying initial states and variations can be
restricted to the admissible domain. Its base trajectory is independent of
the chosen initial variation. -/
theorem lc_admissible_joint_variational_flow {z₀ : LCParameterState}
    (hz₀ : LCAdmissible z₀) (v₀ : LCParameterState) :
    ∃ r > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ L : ℝ≥0,
      ∃ Ψ : (LCParameterState × LCParameterState) → ℝ →
        LCParameterState × LCParameterState,
      ContinuousOn (Function.uncurry Ψ) (Metric.ball (z₀,v₀) r ×ˢ Set.Ioo (-ε) ε) ∧
      (∀ t ∈ Set.Ioo (-ε) ε, LipschitzOnWith L (fun q => Ψ q t) (Metric.ball (z₀,v₀) r)) ∧
      (∀ q ∈ Metric.ball (z₀,v₀) r, Ψ q 0 = q ∧ ∀ t ∈ Set.Ioo (-ε) ε,
        LCAdmissible (Ψ q t).1 ∧
        HasDerivAt (fun s => (Ψ q s).1) (lcAugmentedField (Ψ q t).1) t ∧
        HasDerivAt (fun s => (Ψ q s).2)
          ((fderiv ℝ lcAugmentedField (Ψ q t).1) (Ψ q t).2) t) ∧
      ∀ q ∈ Metric.ball (z₀,v₀) r, ∀ p ∈ Metric.ball (z₀,v₀) r, q.1 = p.1 →
        ∀ t ∈ Set.Ioo (-ε) ε, (Ψ q t).1 = (Ψ p t).1 := by
  obtain ⟨r₀,hr₀,ε₀,hε₀,L,Ψ,hΨ,hLip,hcont⟩ := lc_joint_variational_flow hz₀ v₀
  have hc : ContinuousAt (fun qt => (Ψ qt.1 qt.2).1) ((z₀,v₀),0) :=
    (hcont.continuousAt (prod_mem_nhds (Metric.closedBall_mem_nhds _ hr₀)
      (Icc_mem_nhds (by linarith) hε₀))).fst
  have hi := congrArg Prod.fst (hΨ (z₀,v₀) (Metric.mem_closedBall_self hr₀.le)).1
  have hn : ∀ᶠ qt in 𝓝 ((z₀,v₀),(0 : ℝ)), LCAdmissible (Ψ qt.1 qt.2).1 :=
    hc (by simpa only [hi] using isOpen_lcAdmissible.mem_nhds hz₀)
  obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.mp hn
  let r := min r₀ (δ/2)
  let ε := min ε₀ (δ/2)
  have hr : 0 < r := lt_min hr₀ (by linarith)
  have hε : 0 < ε := lt_min hε₀ (by linarith)
  have hball : Metric.ball (z₀,v₀) r ⊆ Metric.closedBall (z₀,v₀) r₀ := by
    intro q hq
    exact (Metric.mem_ball.mp hq).le.trans (min_le_left _ _)
  have htime : Set.Ioo (-ε) ε ⊆ Set.Ioo (-ε₀) ε₀ := by
    intro t ht
    have hh : ε ≤ ε₀ := min_le_left _ _
    constructor <;> linarith [ht.1,ht.2]
  have hadm : ∀ q ∈ Metric.ball (z₀,v₀) r, ∀ t ∈ Set.Ioo (-ε) ε,
      LCAdmissible (Ψ q t).1 := by
    intro q hq t ht
    apply @hδsub (q,t)
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    refine ⟨(Metric.mem_ball.mp hq).trans_le ?_,?_⟩
    · exact (min_le_right _ _).trans (by linarith)
    · rw [Real.dist_eq,sub_zero,abs_lt]
      have hh : ε ≤ δ/2 := min_le_right _ _
      constructor <;> linarith [ht.1,ht.2]
  refine ⟨r,hr,ε,hε,L,Ψ,hcont.mono (Set.prod_mono hball
    (htime.trans Set.Ioo_subset_Icc_self)),?_,?_,?_⟩
  · intro t ht
    exact (hLip t (Set.Ioo_subset_Icc_self (htime ht))).mono hball
  · intro q hq
    exact ⟨(hΨ q (hball hq)).1,fun t ht =>
      ⟨hadm q hq t ht,(hΨ q (hball hq)).2 t (htime ht)⟩⟩
  · intro q hq p hp heq
    apply lc_augmented_solution_unique_on_interval
      (fun t => (Ψ q t).1) (fun t => (Ψ p t).1) (t₀ := 0)
      ⟨by linarith,hε⟩ (hadm q hq)
      (fun t ht => ((hΨ q (hball hq)).2 t (htime ht)).1)
      (fun t ht => ((hΨ p (hball hp)).2 t (htime ht)).1)
    rw [(hΨ q (hball hq)).1,(hΨ p (hball hp)).1]
    exact heq

/-- On a common neighborhood of the initial state and variation, the actual
tangent flow is the directional initial-data derivative of one base flow. -/
theorem lc_joint_directional_response {z₀ : LCParameterState}
    (hz₀ : LCAdmissible z₀) (v₀ : LCParameterState) :
    ∃ r > (0 : ℝ), ∃ T > (0 : ℝ), ∃ L : ℝ≥0, ∃ Φ : LCParameterState → ℝ → LCParameterState,
      ∃ V : (LCParameterState × LCParameterState) → ℝ → LCParameterState,
      ContinuousOn (Function.uncurry V) (Metric.ball (z₀,v₀) r ×ˢ Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, LipschitzOnWith L (fun z => Φ z t) (Metric.ball z₀ r)) ∧
      (∀ z ∈ Metric.ball z₀ r, Φ z 0 = z ∧ ∀ t ∈ Set.Icc 0 T,
        LCAdmissible (Φ z t) ∧ HasDerivAt (Φ z) (lcAugmentedField (Φ z t)) t) ∧
      ∀ z ∈ Metric.ball z₀ r, ∀ v ∈ Metric.ball v₀ r, V (z,v) 0 = v ∧
        ∀ t ∈ Set.Icc 0 T,
        HasDerivAt (fun h : ℝ => Φ (z+h • v) t) (V (z,v) t) 0 ∧
        HasDerivAt (V (z,v)) ((fderiv ℝ lcAugmentedField (Φ z t)) (V (z,v) t)) t := by
  obtain ⟨R,hR,M,hadm,hD,_⟩ := lc_local_quadratic_remainder hz₀
  obtain ⟨r₀,hr₀,ε,hε,L,Ψ,hcont,hLip,hΨ,hind⟩ := lc_admissible_joint_variational_flow hz₀ v₀
  have hq₀ : (z₀,v₀) ∈ Metric.ball (z₀,v₀) r₀ := Metric.mem_ball_self hr₀
  have hc : ContinuousAt (fun qt => (Ψ qt.1 qt.2).1) ((z₀,v₀),0) :=
    (hcont.continuousAt (prod_mem_nhds (Metric.ball_mem_nhds _ hr₀)
      (Ioo_mem_nhds (by linarith) hε))).fst
  have hi := congrArg Prod.fst (hΨ (z₀,v₀) hq₀).1
  have hn : (fun qt => (Ψ qt.1 qt.2).1) ⁻¹' Metric.ball z₀ R ∈ 𝓝 ((z₀,v₀),(0 : ℝ)) := by
    apply hc
    simpa only [hi] using Metric.ball_mem_nhds z₀ hR
  obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.mp hn
  let r := min r₀ (δ/2)
  let T := min ε (δ/2)/2
  have hr : 0 < r := lt_min hr₀ (by linarith)
  have hT : 0 < T := half_pos (lt_min hε (by linarith))
  have htime : ∀ t ∈ Set.Icc 0 T, t ∈ Set.Ioo (-ε) ε := by
    intro t ht
    have hh := min_le_left ε (δ/2)
    dsimp [T] at ht
    constructor <;> linarith [ht.1,ht.2]
  have hpair : ∀ z ∈ Metric.ball z₀ r, ∀ v ∈ Metric.ball v₀ r,
      (z,v) ∈ Metric.ball (z₀,v₀) r₀ := by
    intro z hz v hv
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨hz.trans_le (min_le_left _ _),hv.trans_le (min_le_left _ _)⟩
  have hv₀ : v₀ ∈ Metric.ball v₀ r := Metric.mem_ball_self hr
  let Φ := fun z t => (Ψ (z,v₀) t).1
  let V := fun q t => (Ψ q t).2
  have hstay : ∀ z ∈ Metric.ball z₀ r, ∀ t ∈ Set.Icc 0 T, Φ z t ∈ Metric.ball z₀ R := by
    intro z hz t ht
    apply @hδsub ((z,v₀),t)
    rw [Metric.mem_ball,Prod.dist_eq,Prod.dist_eq,dist_self,max_eq_left (dist_nonneg),max_lt_iff]
    have hrd : r ≤ δ/2 := min_le_right r₀ (δ/2)
    refine ⟨hz.trans_le (show r ≤ δ by linarith),?_⟩
    rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    have hh := min_le_right ε (δ/2)
    dsimp [T] at ht
    linarith [ht.2]
  have hbase : ∀ z ∈ Metric.ball z₀ r, Φ z 0 = z ∧
      ContinuousOn (Φ z) (Set.Icc 0 T) ∧ ∀ t ∈ Set.Icc 0 T,
      Φ z t ∈ Metric.ball z₀ R ∧ HasDerivAt (Φ z) (lcAugmentedField (Φ z t)) t := by
    intro z hz
    have hd := fun t ht => ((hΨ (z,v₀) (hpair z hz v₀ hv₀)).2 t (htime t ht)).2.1
    exact ⟨congrArg Prod.fst (hΨ (z,v₀) (hpair z hz v₀ hv₀)).1,
      fun t ht => (hd t ht).continuousAt.continuousWithinAt,
      fun t ht => ⟨hstay z hz t ht,hd t ht⟩⟩
  have hBL : ∀ t ∈ Set.Icc 0 T, LipschitzOnWith L (fun z => Φ z t) (Metric.ball z₀ r) := by
    intro t ht
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hh := (hLip t (htime t ht)).dist_le_mul (x,v₀) (hpair x hx v₀ hv₀)
      (y,v₀) (hpair y hy v₀ hv₀)
    rw [Prod.dist_eq (x := (x,v₀)) (y := (y,v₀)),dist_self,max_eq_left (dist_nonneg)] at hh
    rw [Prod.dist_eq] at hh
    exact (le_max_left _ _).trans hh
  have hvar : ∀ v ∈ Metric.ball v₀ r, ∀ z ∈ Metric.ball z₀ r,
      V (z,v) 0 = v ∧ ∀ t ∈ Set.Icc 0 T,
        HasDerivAt (V (z,v)) ((fderiv ℝ lcAugmentedField (Φ z t)) (V (z,v) t)) t := by
    intro v hv z hz
    refine ⟨congrArg Prod.snd (hΨ (z,v) (hpair z hz v hv)).1,?_⟩
    intro t ht
    have hd := ((hΨ (z,v) (hpair z hz v hv)).2 t (htime t ht)).2.2
    have heq := hind (z,v) (hpair z hz v hv) (z,v₀) (hpair z hz v₀ hv₀) rfl t (htime t ht)
    change HasDerivAt (V (z,v)) ((fderiv ℝ lcAugmentedField (Ψ (z,v) t).1) (V (z,v) t)) t at hd
    rw [heq] at hd
    exact hd
  refine ⟨r,hr,T,hT,L,Φ,V,?_,hBL,?_,?_⟩
  · exact hcont.snd.mono (Set.prod_mono (Metric.ball_subset_ball (min_le_left _ _)) htime)
  · intro z hz
    exact ⟨(hbase z hz).1,fun t ht =>
      ⟨hadm _ (hstay z hz t ht),((hbase z hz).2.2 t ht).2⟩⟩
  · intro z hz v hv
    refine ⟨(hvar v hv z hz).1,?_⟩
    intro t ht
    refine ⟨?_,(hvar v hv z hz).2 t ht⟩
    apply common_flow_directional_derivative lcAugmentedField Metric.isOpen_ball (convex_ball z₀ R)
      (fun z hz => (contDiffAt_lcAugmentedField (hadm z hz)).differentiableAt (by simp))
      hD Φ (fun z => V (z,v)) v hbase hBL _ hz ht
    intro z hz
    exact ⟨(hvar v hv z hz).1,
      fun t ht => ((hvar v hv z hz).2 t ht).continuousAt.continuousWithinAt,
      fun t ht => (hvar v hv z hz).2 t (Set.Ico_subset_Icc_self ht)⟩

end ACS4









