import ACS4.VariationalFlow
import ACS4.LCReflection
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section
namespace ACS4

/-- Normalized binary launch X = -1, X_s = A + i P. The exterior position
is real Y and its velocity is B + i k P. The inner energy is quadratic in P. -/
def lcLaunchState (μ A Y B k P : ℝ) : LCState :=
  (Complex.I, (P : ℂ)/2-(A/2 : ℝ)*Complex.I,
    (A^2+P^2)/2-μ, (Y : ℂ), (B : ℂ)+(k*P : ℝ)*Complex.I)

def lcLaunchDerivative (k P : ℝ) : LCState :=
  (0,1/2,P,0,(k : ℂ)*Complex.I)

theorem lc_launch_position (μ A Y B k P : ℝ) :
    (lcLaunchState μ A Y B k P).1^2 = -1 := by simp [lcLaunchState]

/-- Symmetric launch data cancel the quadratic energy term exactly. -/
theorem lc_launch_symmetric_difference (μ A Y B k P : ℝ) :
    lcLaunchState μ A Y B k P-lcLaunchState μ A Y B k (-P) =
      (2*P) • lcLaunchDerivative k 0 := by
  ext <;> simp [lcLaunchState,lcLaunchDerivative,Complex.real_smul,
    Complex.mul_re,Complex.mul_im] <;> ring

theorem lc_launch_symmetric_secant (μ A Y B k P : ℝ) (hP : P ≠ 0) :
    (2*P)⁻¹ • (lcLaunchState μ A Y B k P-lcLaunchState μ A Y B k (-P)) =
      lcLaunchDerivative k 0 := by
  rw [lc_launch_symmetric_difference,smul_smul,inv_mul_cancel₀ (mul_ne_zero (by norm_num) hP),one_smul]

theorem lc_launch_velocity (μ A Y B k P : ℝ) :
    2*(lcLaunchState μ A Y B k P).1*(lcLaunchState μ A Y B k P).2.1 =
      (A : ℂ)+(P : ℂ)*Complex.I := by
  apply Complex.ext <;>
    simp [lcLaunchState,Complex.mul_re,Complex.mul_im] <;> ring

theorem lc_launch_constraint (μ A Y B k P : ℝ) :
    2*‖(lcLaunchState μ A Y B k P).2.1‖^2-μ =
      (lcLaunchState μ A Y B k P).2.2.1*‖(lcLaunchState μ A Y B k P).1‖^2 := by
  simp [lcLaunchState,Complex.sq_norm,Complex.normSq_apply,
    Complex.mul_re,Complex.mul_im]
  ring

theorem lc_launch_reflect (μ A Y B k P : ℝ) :
    lcLaunchState μ A Y B k (-P) = lcReflect (lcLaunchState μ A Y B k P) := by
  simp [lcLaunchState,lcReflect,neg_div]
  ring

theorem lc_launch_hasDerivAt (μ A Y B k P : ℝ) :
    HasDerivAt (lcLaunchState μ A Y B k) (lcLaunchDerivative k P) P := by
  have hW : HasDerivAt (fun p : ℝ => (p : ℂ)/2-(A/2 : ℝ)*Complex.I) (1/2 : ℂ) P := by
    simpa using (((hasDerivAt_id P).ofReal_comp.div_const (2 : ℂ)).sub_const
      ((A/2 : ℝ)*Complex.I))
  have hh : HasDerivAt (fun p : ℝ => (A^2+p^2)/2-μ) P P := by
    have hs : HasDerivAt (fun p : ℝ => p^2) (2*P) P := by
      simpa using hasDerivAt_pow 2 P
    convert ((hs.const_add (A^2)).div_const 2).sub_const μ using 1; ring
  have hE : HasDerivAt (fun p : ℝ => (B : ℂ)+(k*p : ℝ)*Complex.I)
      ((k : ℂ)*Complex.I) P := by
    simpa using ((((hasDerivAt_id P).const_mul k).ofReal_comp.mul_const Complex.I).const_add (B : ℂ))
  exact (hasDerivAt_const P Complex.I).prodMk (hW.prodMk (hh.prodMk
    ((hasDerivAt_const P (Y : ℂ)).prodMk hE)))

open Filter Topology
open scoped NNReal

def lcAugmentedLaunch (p : LCParameters) (A Y B k P : ℝ) : LCParameterState :=
  (p,lcLaunchState (p.1+p.2.1) A Y B k P)

theorem lc_augmented_launch_hasDerivAt (p : LCParameters) (A Y B k P : ℝ) :
    HasDerivAt (lcAugmentedLaunch p A Y B k) (0,lcLaunchDerivative k P) P :=
  (hasDerivAt_const P p).prodMk (lc_launch_hasDerivAt _ A Y B k P)

theorem lc_augmented_launch_symmetric_secant (p : LCParameters) (A Y B k P : ℝ)
    (hP : P ≠ 0) :
    (2*P)⁻¹ • (lcAugmentedLaunch p A Y B k P-lcAugmentedLaunch p A Y B k (-P)) =
      (0,lcLaunchDerivative k 0) := by
  apply Prod.ext
  · simp [lcAugmentedLaunch]
  · exact lc_launch_symmetric_secant _ A Y B k P hP

/-- The initial secant error is exactly the exterior transverse coefficient.
In particular its bound is independent of the nonzero inner parameter P. -/
theorem lc_augmented_launch_secant_error (p : LCParameters) (A Y B k P : ℝ)
    (hP : P ≠ 0) :
    ‖(2*P)⁻¹ • (lcAugmentedLaunch p A Y B k P-lcAugmentedLaunch p A Y B k (-P))-
      (0,lcLaunchDerivative 0 0)‖ = |k| := by
  rw [lc_augmented_launch_symmetric_secant p A Y B k P hP]
  simp [lcLaunchDerivative,Prod.norm_def,norm_mul,Complex.norm_real,Real.norm_eq_abs]

theorem lc_launch_angular_momentum (μ A Y B k P : ℝ) :
    2*cross (components (lcLaunchState μ A Y B k P).1)
      (components (lcLaunchState μ A Y B k P).2.1) = -P := by
  simp [lcLaunchState,cross,components]
  ring

theorem lc_launch_admissible_iff (p : LCParameters) (A Y B k P : ℝ) :
    LCAdmissible (lcAugmentedLaunch p A Y B k P) ↔
      p.1+p.2.1 ≠ 0 ∧ Y-p.1/(p.1+p.2.1)*p.2.2.2 ≠ 0 ∧
        Y+p.2.1/(p.1+p.2.1)*p.2.2.2 ≠ 0 := by
  simp [LCAdmissible,lcAugmentedLaunch,lcLaunchState,Complex.real_smul]
  intro _
  norm_cast

/-- With the physical exterior coordinate Y = y + α x, admissibility reduces
to the two ordinary nonzero exterior separations y and y+x. -/
theorem lc_physical_launch_admissible (a b c x y A B k P : ℝ)
    (hμ : a+b ≠ 0) (hy : y ≠ 0) (hyx : y+x ≠ 0) :
    LCAdmissible (lcAugmentedLaunch (a,b,c,x) A (y+a/(a+b)*x) B k P) := by
  rw [lc_launch_admissible_iff]
  refine ⟨hμ,?_,?_⟩
  · simpa using hy
  · have heq : y+a/(a+b)*x+b/(a+b)*x = y+x := by field_simp; ring
    simpa only [heq] using hyx

/-- A Lipschitz map has the same response along a differentiable initial
curve as along its tangent line, provided that line response exists. -/
theorem lipschitz_transfer_initial_derivative
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (g : ℝ → E) {U : Set E} {L : ℝ≥0} {v₀ : E} {w₀ : F}
    (hU : IsOpen U) (hg₀ : g 0 ∈ U) (hL : LipschitzOnWith L f U)
    (hg : HasDerivAt g v₀ 0)
    (hd : HasDerivAt (fun h : ℝ => f (g 0+h • v₀)) w₀ 0) :
    HasDerivAt (fun h => f (g h)) w₀ 0 := by
  have hnear : ∀ᶠ h in 𝓝 (0 : ℝ), g h ∈ U ∧ g 0+h • v₀ ∈ U := by
    have hc : ContinuousAt (fun h : ℝ => g 0+h • v₀) 0 := by fun_prop
    have h₁ : ∀ᶠ h in 𝓝 (0 : ℝ), g h ∈ U := hg.continuousAt (hU.mem_nhds hg₀)
    have h₂ : ∀ᶠ h in 𝓝 (0 : ℝ), g 0+h • v₀ ∈ U :=
      hc (by simpa only [zero_smul,add_zero] using hU.mem_nhds hg₀)
    exact h₁.and h₂
  have hb : (fun h : ℝ => f (g h)-f (g 0+h • v₀)) =O[𝓝 0]
      (fun h => g h-(g 0+h • v₀)) := by
    apply Asymptotics.IsBigO.of_bound (L : ℝ)
    filter_upwards [hnear] with h hh
    simpa only [dist_eq_norm] using hL.dist_le_mul (g h) hh.1 (g 0+h • v₀) hh.2
  have hgsmall : (fun h : ℝ => g h-(g 0+h • v₀)) =o[𝓝 0] (fun h => h) := by
    simpa only [sub_zero,sub_add_eq_sub_sub] using hg.isLittleO
  have hdsmall : (fun h : ℝ => f (g 0+h • v₀)-f (g 0)-h • w₀) =o[𝓝 0] (fun h => h) := by
    simpa only [sub_zero,zero_smul,add_zero] using hd.isLittleO
  have hsum := (hb.trans_isLittleO hgsmall).add hdsmall
  rw [hasDerivAt_iff_isLittleO]
  simp only [sub_zero]
  convert hsum using 1
  funext h
  abel

/-- A differentiable, possibly nonlinear initial family has an actual LC
solution family and a transverse derivative satisfying the variational ODE. -/
theorem lc_differentiable_initial_curve (g : ℝ → LCParameterState)
    {v₀ : LCParameterState} (hadm : LCAdmissible (g 0)) (hg : HasDerivAt g v₀ 0) :
    ∃ T > (0 : ℝ), ∃ X : ℝ → ℝ → LCParameterState, ∃ v : ℝ → LCParameterState,
      v 0 = v₀ ∧ ContinuousOn v (Set.Icc 0 T) ∧
      (∀ᶠ h in 𝓝 (0 : ℝ), X h 0 = g h ∧
        ∀ t ∈ Set.Icc 0 T, HasDerivAt (X h) (lcAugmentedField (X h t)) t) ∧
      ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun h => X h t) (v t) 0 ∧
        HasDerivAt v ((fderiv ℝ lcAugmentedField (X 0 t)) (v t)) t := by
  obtain ⟨r,hr,T,hT,L,Φ,V,hLip,hΦ,hV,hVt,hflow⟩ :=
    lc_continuous_directional_response hadm v₀
  have hb : g 0 ∈ Metric.ball (g 0) r := Metric.mem_ball_self hr
  have hnear : ∀ᶠ h in 𝓝 (0 : ℝ), g h ∈ Metric.ball (g 0) r :=
    hg.continuousAt (Metric.ball_mem_nhds (g 0) hr)
  refine ⟨T,hT,fun h t => Φ (g h) t,V (g 0),(hflow _ hb).2.1,?_,?_,?_⟩
  · intro t ht
    exact (((hflow _ hb).2.2 t ht).2.2).continuousAt.continuousWithinAt
  · filter_upwards [hnear] with h hh
    exact ⟨(hflow _ hh).1,fun t ht => ((hflow _ hh).2.2 t ht).1⟩
  · intro t ht
    refine ⟨?_,((hflow _ hb).2.2 t ht).2.2⟩
    exact lipschitz_transfer_initial_derivative (fun z => Φ z t) g Metric.isOpen_ball hb
      (hLip t ht) hg ((hflow _ hb).2.2 t ht).2.1

theorem lc_launch_transverse_response (p : LCParameters) (A Y B k : ℝ)
    (hadm : LCAdmissible (lcAugmentedLaunch p A Y B k 0)) :
    ∃ T > (0 : ℝ), ∃ X : ℝ → ℝ → LCParameterState, ∃ v : ℝ → LCParameterState,
      v 0 = (0,lcLaunchDerivative k 0) ∧ ContinuousOn v (Set.Icc 0 T) ∧
      (∀ᶠ P in 𝓝 (0 : ℝ), X P 0 = lcAugmentedLaunch p A Y B k P ∧
        ∀ t ∈ Set.Icc 0 T, HasDerivAt (X P) (lcAugmentedField (X P t)) t) ∧
      ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun P => X P t) (v t) 0 ∧
        HasDerivAt v ((fderiv ℝ lcAugmentedField (X 0 t)) (v t)) t :=
  lc_differentiable_initial_curve _ hadm (lc_augmented_launch_hasDerivAt p A Y B k 0)

/-- At zero spatial scale the regularized binary is the Kepler system;
the external momentum and inner energy have zero derivatives. -/
theorem lc_zero_scale_field (a b c : ℝ) (s : LCState) :
    lcThreeBodyField a b c 0 s =
      (s.2.1,(s.2.2.1/2) • s.1,0,‖s.1‖^2 • s.2.2.2.2,0) := by
  simp [lcThreeBodyField,lcAcceleration,lcEnergyRate]

theorem lc_kepler_angular_hasDerivAt (Z W : ℝ → ℂ) (h t : ℝ)
    (hZ : HasDerivAt Z (W t) t) (hW : HasDerivAt W ((h/2) • Z t) t) :
    HasDerivAt (fun s => 2*cross (components (Z s)) (components (W s))) 0 t := by
  have hd := (cross_hasDerivAt Z W _ _ t hZ hW).const_mul 2
  convert hd using 1
  simp only [cross,components,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  ring

theorem lc_kepler_angular_preserved (Z W : ℝ → ℂ) (h : ℝ → ℝ) {a b : ℝ}
    (hab : a ≤ b)
    (hZ : ∀ t ∈ Set.Icc a b, HasDerivAt Z (W t) t)
    (hW : ∀ t ∈ Set.Icc a b, HasDerivAt W ((h t/2) • Z t) t) :
    ∀ t ∈ Set.Icc a b,
      2*cross (components (Z t)) (components (W t)) =
        2*cross (components (Z a)) (components (W a)) := by
  intro t ht
  have hd := fun s (hs : s ∈ Set.Icc a b) =>
    (lc_kepler_angular_hasDerivAt Z W (h s) s (hZ s hs) (hW s hs)).hasDerivWithinAt
      (s := Set.Icc a b)
  have hb := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun s hs => le_refl ‖(0 : ℝ)‖) (show a ∈ Set.Icc a b from ⟨le_rfl,hab⟩) ht
  simpa only [norm_zero,zero_mul,norm_le_zero_iff,sub_eq_zero] using hb

/-- The zero-scale field and the exact launch imply the angular identity
throughout the regularized trajectory, including any binary collision. -/
theorem lc_zero_scale_launch_angular (a b c A Y B k P : ℝ) (s : ℝ → LCState)
    {T : ℝ} (hT : 0 ≤ T)
    (hs : ∀ t ∈ Set.Icc 0 T, HasDerivAt s (lcThreeBodyField a b c 0 (s t)) t)
    (hinit : s 0 = lcLaunchState (a+b) A Y B k P) :
    ∀ t ∈ Set.Icc 0 T,
      2*cross (components (s t).1) (components (s t).2.1) = -P := by
  have hd : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt (fun u => (s u).1) (s t).2.1 t ∧
      HasDerivAt (fun u => (s u).2.1) (((s t).2.2.1/2) • (s t).1) t := by
    intro t ht
    have h := hs t ht
    rw [lc_zero_scale_field] at h
    exact ⟨h.fst,h.snd.fst⟩
  intro t ht
  rw [lc_kepler_angular_preserved (fun u => (s u).1) (fun u => (s u).2.1)
    (fun u => (s u).2.2.1) hT (fun u hu => (hd u hu).1) (fun u hu => (hd u hu).2) t ht,
    hinit]
  exact lc_launch_angular_momentum _ A Y B k P

/-- The collision calculation uses only a differentiable actual family and
its angular identity, with no inverse physical clock at the reference collision. -/
theorem lc_collision_response_identity (Z W : ℝ → ℂ) {dZ dW : ℂ} {c : ℝ}
    (hZ : HasDerivAt Z dZ 0) (hW : HasDerivAt W dW 0)
    (hZ0 : Z 0 = 0) (hW0 : W 0 = (c : ℂ)*Complex.I)
    (hangular : ∀ᶠ P in 𝓝 (0 : ℝ),
      2*cross (components (Z P)) (components (W P)) = -P) :
    2*c*dZ.re = -1 := by
  have hd := (cross_hasDerivAt Z W dZ dW 0 hZ hW).const_mul 2
  have hfun : (fun P : ℝ => -P) =ᶠ[𝓝 0]
      (fun P => 2*cross (components (Z P)) (components (W P))) := by
    filter_upwards [hangular] with P hP
    exact hP.symm
  have heq : HasDerivAt (fun P : ℝ => -P)
      (2*(cross (components dZ) (components (W 0))+
        cross (components (Z 0)) (components dW))) 0 := hd.congr_of_eventuallyEq hfun
  have hval := heq.unique ((hasDerivAt_id (0 : ℝ)).neg)
  simpa [hZ0,hW0,cross,components,Complex.mul_re,Complex.mul_im,mul_assoc,mul_comm,mul_left_comm] using hval

theorem lc_collision_response_pos (Z W : ℝ → ℂ) {dZ dW : ℂ} {c : ℝ}
    (hZ : HasDerivAt Z dZ 0) (hW : HasDerivAt W dW 0)
    (hZ0 : Z 0 = 0) (hW0 : W 0 = (c : ℂ)*Complex.I) (hc : c < 0)
    (hangular : ∀ᶠ P in 𝓝 (0 : ℝ),
      2*cross (components (Z P)) (components (W P)) = -P) : 0 < dZ.re := by
  have heq := lc_collision_response_identity Z W hZ hW hZ0 hW0 hangular
  nlinarith

open scoped NNReal in
/-- One actual local LC flow transports every differentiable initial curve
whose value and derivative lie in the specified neighborhoods. The initial
curve may be the nonlinear endpoint curve of earlier flow segments. -/
theorem lc_joint_initial_curve_response {z₀ : LCParameterState}
    (hz₀ : LCAdmissible z₀) (v₀ : LCParameterState) :
    ∃ r > (0 : ℝ), ∃ T > (0 : ℝ), ∃ L : ℝ≥0,
      ∃ Φ : LCParameterState → ℝ → LCParameterState,
      ∃ V : (LCParameterState × LCParameterState) → ℝ → LCParameterState,
      ContinuousOn (Function.uncurry Φ) (Metric.ball z₀ r ×ˢ Set.Icc 0 T) ∧
      ContinuousOn (Function.uncurry V) (Metric.ball (z₀,v₀) r ×ˢ Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, LipschitzOnWith L (fun z => Φ z t) (Metric.ball z₀ r)) ∧
      (∀ z ∈ Metric.ball z₀ r, Φ z 0 = z ∧ ∀ t ∈ Set.Icc 0 T,
        LCAdmissible (Φ z t) ∧ HasDerivAt (Φ z) (lcAugmentedField (Φ z t)) t) ∧
      ∀ (g : ℝ → LCParameterState) (v : LCParameterState),
        g 0 ∈ Metric.ball z₀ r → v ∈ Metric.ball v₀ r → HasDerivAt g v 0 →
        V (g 0,v) 0 = v ∧ ∀ t ∈ Set.Icc 0 T,
          HasDerivAt (fun h : ℝ => Φ (g h) t) (V (g 0,v) t) 0 ∧
          HasDerivAt (V (g 0,v))
            ((fderiv ℝ lcAugmentedField (Φ (g 0) t)) (V (g 0,v) t)) t := by
  obtain ⟨r,hr,T,hT,L,Φ,V,hcont,hLip,hbase,hvar⟩ := lc_joint_directional_response hz₀ v₀
  have hΦcont : ContinuousOn (Function.uncurry Φ) (Metric.ball z₀ r ×ˢ Set.Icc 0 T) := by
    apply continuousOn_prod_of_continuousOn_lipschitzOnWith _ L _ hLip
    intro z hz t ht
    exact ((hbase z hz).2 t ht).2.continuousAt.continuousWithinAt
  refine ⟨r,hr,T,hT,L,Φ,V,hΦcont,hcont,hLip,hbase,?_⟩
  intro g v hg hv hd
  refine ⟨(hvar (g 0) hg v hv).1,?_⟩
  intro t ht
  have hresponse := (hvar (g 0) hg v hv).2 t ht
  exact ⟨lipschitz_transfer_initial_derivative (fun z => Φ z t) g Metric.isOpen_ball hg
    (hLip t ht) hd hresponse.1,hresponse.2⟩

/-- Opposite transverse launches produce reflected actual solutions on
the whole closed comparison interval, including its initial endpoint. -/
theorem lc_opposite_launch_solutions_reflect (γ η : ℝ → LCParameterState)
    (p : LCParameters) (A Y B k P : ℝ) {T : ℝ} (hT : 0 < T)
    (hadm : ∀ t ∈ Set.Icc 0 T, LCAdmissible (γ t))
    (hγ : ∀ t ∈ Set.Icc 0 T, HasDerivAt γ (lcAugmentedField (γ t)) t)
    (hη : ∀ t ∈ Set.Icc 0 T, HasDerivAt η (lcAugmentedField (η t)) t)
    (hiγ : γ 0 = lcAugmentedLaunch p A Y B k P)
    (hiη : η 0 = lcAugmentedLaunch p A Y B k (-P)) :
    ∀ t ∈ Set.Icc 0 T, lcAugmentedReflect (γ t) = η t := by
  apply lc_augmented_solutions_reflect_on_Icc γ η hT hadm hγ hη
  rw [hiγ,hiη]
  apply Prod.ext
  · rfl
  · exact (lc_launch_reflect _ A Y B k P).symm

end ACS4



