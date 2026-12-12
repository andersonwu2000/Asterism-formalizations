import ACS4.LeviCivita
import ACS4.JacobiDynamics
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.ExistUnique

noncomputable section
namespace ACS4
open scoped ContDiff

theorem contDiffAt_newtonKernel {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ newtonKernel z := by
  exact (((contDiffAt_id.norm ℂ hz).pow 3).inv
    (pow_ne_zero 3 (norm_ne_zero_iff.mpr hz))).smul contDiffAt_id

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiffAt_jacobiInnerPerturbation
    (a b c : E → ℝ) (u y : E → ℂ) (p : E)
    (ha : ContDiffAt ℝ ∞ a p) (hb : ContDiffAt ℝ ∞ b p) (hc : ContDiffAt ℝ ∞ c p)
    (hu : ContDiffAt ℝ ∞ u p) (hy : ContDiffAt ℝ ∞ y p)
    (hab : a p+b p ≠ 0)
    (hplus : y p+(a p/(a p+b p)) • u p ≠ 0)
    (hminus : y p-(b p/(a p+b p)) • u p ≠ 0) :
    ContDiffAt ℝ ∞ (fun x => jacobiInnerPerturbation (a x) (b x) (c x) (u x) (y x)) p := by
  have hα := ha.div (ha.add hb) hab
  have hβ := hb.div (ha.add hb) hab
  exact hc.smul (((contDiffAt_newtonKernel hminus).comp p (hy.sub (hβ.smul hu))).sub
    ((contDiffAt_newtonKernel hplus).comp p (hy.add (hα.smul hu))))

theorem contDiffAt_jacobiOuterAcceleration
    (a b c : E → ℝ) (u y : E → ℂ) (p : E)
    (ha : ContDiffAt ℝ ∞ a p) (hb : ContDiffAt ℝ ∞ b p) (hc : ContDiffAt ℝ ∞ c p)
    (hu : ContDiffAt ℝ ∞ u p) (hy : ContDiffAt ℝ ∞ y p)
    (hab : a p+b p ≠ 0)
    (hplus : y p+(a p/(a p+b p)) • u p ≠ 0)
    (hminus : y p-(b p/(a p+b p)) • u p ≠ 0) :
    ContDiffAt ℝ ∞ (fun x => jacobiOuterAcceleration (a x) (b x) (c x) (u x) (y x)) p := by
  have hα := ha.div (ha.add hb) hab
  have hβ := hb.div (ha.add hb) hab
  have hp : ContDiffAt ℝ ∞ (fun x => newtonKernel (y x+(a x/(a x+b x)) • u x)) p :=
    by simpa only [Function.comp_def, Pi.div_apply, Pi.smul_apply'] using
      (contDiffAt_newtonKernel hplus).comp p (hy.add (hα.smul hu))
  have hm : ContDiffAt ℝ ∞ (fun x => newtonKernel (y x-(b x/(a x+b x)) • u x)) p :=
    by simpa only [Function.comp_def, Pi.div_apply, Pi.smul_apply'] using
      (contDiffAt_newtonKernel hminus).comp p (hy.sub (hβ.smul hu))
  have hk : ContDiffAt ℝ ∞ (fun x => -(a x+b x+c x)/(a x+b x)) p :=
    ((ha.add hb).add hc).neg.div (ha.add hb) hab
  have hv : ContDiffAt ℝ ∞ (fun x => b x • newtonKernel (y x+(a x/(a x+b x)) • u x)+
      a x • newtonKernel (y x-(b x/(a x+b x)) • u x)) p := (hb.smul hp).add (ha.smul hm)
  exact hk.smul hv

/-- The inner LC field remains smooth at Z=0. Only the external force needs
its own smoothness proof; no inner noncollision condition is used here. -/
theorem contDiffAt_lcAcceleration (Z F : E → ℂ) (h : E → ℝ) (p : E)
    (hZ : ContDiffAt ℝ ∞ Z p) (hF : ContDiffAt ℝ ∞ F p) (hh : ContDiffAt ℝ ∞ h p) :
    ContDiffAt ℝ ∞ (fun x => lcAcceleration (Z x) (h x) (F x)) p := by
  have hconj := Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp p hZ
  exact ((hh.div_const 2).smul hZ).add (((hZ.norm_sq ℂ).div_const 2).smul (hconj.mul hF))

theorem contDiffAt_lcEnergyRate (Z W F : E → ℂ) (p : E)
    (hZ : ContDiffAt ℝ ∞ Z p) (hW : ContDiffAt ℝ ∞ W p) (hF : ContDiffAt ℝ ∞ F p) :
    ContDiffAt ℝ ∞ (fun x => lcEnergyRate (Z x) (W x) (F x)) p := by
  have hconj := Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp p (hZ.mul hW)
  exact contDiffAt_const.mul (Complex.reCLM.contDiff.contDiffAt.comp p (hconj.mul hF))

abbrev LCState := ℂ × ℂ × ℝ × ℂ × ℂ

/-- State order is (Z,W,h,Y,P). The scale may be zero; the inner collision
Z=0 is also included whenever the exterior distances remain nonzero. -/
def lcThreeBodyField (a b c scale : ℝ) (s : LCState) : LCState :=
  let z := s.1
  let w := s.2.1
  let h := s.2.2.1
  let y := s.2.2.2.1
  let p := s.2.2.2.2
  let f := scale^2 • jacobiInnerPerturbation a b c (scale • z^2) y
  (w, lcAcceleration z h f, lcEnergyRate z w f, ‖z‖^2 • p,
    (scale^3*‖z‖^2) • jacobiOuterAcceleration a b c (scale • z^2) y)

theorem contDiffAt_lcThreeBodyField (a b c scale : E → ℝ) (s : E → LCState) (p : E)
    (ha : ContDiffAt ℝ ∞ a p) (hb : ContDiffAt ℝ ∞ b p) (hc : ContDiffAt ℝ ∞ c p)
    (hx : ContDiffAt ℝ ∞ scale p) (hs : ContDiffAt ℝ ∞ s p)
    (hab : a p+b p ≠ 0)
    (hplus : (s p).2.2.2.1+(a p/(a p+b p)) • (scale p • (s p).1^2) ≠ 0)
    (hminus : (s p).2.2.2.1-(b p/(a p+b p)) • (scale p • (s p).1^2) ≠ 0) :
    ContDiffAt ℝ ∞ (fun v => lcThreeBodyField (a v) (b v) (c v) (scale v) (s v)) p := by
  have hz := hs.fst
  have hw := hs.snd.fst
  have hh := hs.snd.snd.fst
  have hy := hs.snd.snd.snd.fst
  have hp := hs.snd.snd.snd.snd
  have hu : ContDiffAt ℝ ∞ (fun v => scale v • (s v).1^2) p := hx.smul (hz.pow 2)
  have hfi := contDiffAt_jacobiInnerPerturbation a b c
    (fun v => scale v • (s v).1^2) (fun v => (s v).2.2.2.1) p ha hb hc hu hy hab hplus hminus
  have hgi := contDiffAt_jacobiOuterAcceleration a b c
    (fun v => scale v • (s v).1^2) (fun v => (s v).2.2.2.1) p ha hb hc hu hy hab hplus hminus
  have hf : ContDiffAt ℝ ∞ (fun v => scale v^2 •
      jacobiInnerPerturbation (a v) (b v) (c v) (scale v • (s v).1^2) (s v).2.2.2.1) p :=
    (hx.pow 2).smul hfi
  have hacc := contDiffAt_lcAcceleration _ _ _ p hz hf hh
  have he := contDiffAt_lcEnergyRate _ _ _ p hz hw hf
  have hr := hz.norm_sq ℂ
  exact hw.prodMk (hacc.prodMk (he.prodMk ((hr.smul hp).prodMk (((hx.pow 3).mul hr).smul hgi))))

/-- The full regularized system has solutions on one common time interval
for every nearby initial state. This includes initial inner collisions. -/
theorem lcThreeBody_local_solutions (a b c scale : ℝ) (s₀ : LCState)
    (hab : a+b ≠ 0)
    (hplus : s₀.2.2.2.1+(a/(a+b)) • (scale • s₀.1^2) ≠ 0)
    (hminus : s₀.2.2.2.1-(b/(a+b)) • (scale • s₀.1^2) ≠ 0) :
    ∃ r > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ s ∈ Metric.closedBall s₀ r,
      ∃ γ : ℝ → LCState, γ 0 = s ∧
        ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt γ (lcThreeBodyField a b c scale (γ t)) t := by
  have hf := contDiffAt_lcThreeBodyField (fun _ : LCState => a) (fun _ => b)
    (fun _ => c) (fun _ => scale) id s₀ contDiffAt_const contDiffAt_const
    contDiffAt_const contDiffAt_const contDiffAt_id hab hplus hminus
  have hf1 : ContDiffAt ℝ 1 (lcThreeBodyField a b c scale) s₀ := hf.of_le (by simp)
  simpa only [zero_sub, zero_add] using
    hf1.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt 0

/-- Solutions of the complete vector field preserve the LC constraint,
including on both sides of the selected initial time. -/
theorem lcThreeBody_constraint_preserved (a b c scale : ℝ) (γ : ℝ → LCState)
    {ε : ℝ} (hε : 0 < ε)
    (hγ : ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt γ (lcThreeBodyField a b c scale (γ t)) t)
    (hinit : 2*‖(γ 0).2.1‖^2-(a+b) = (γ 0).2.2.1*‖(γ 0).1‖^2) :
    ∀ t ∈ Set.Ioo (-ε) ε,
      2*‖(γ t).2.1‖^2-(a+b) = (γ t).2.2.1*‖(γ t).1‖^2 := by
  have hd : ∀ t ∈ Set.Ioo (-ε) ε,
      HasDerivWithinAt (fun r => 2*‖(γ r).2.1‖^2-(a+b)-(γ r).2.2.1*‖(γ r).1‖^2)
        0 (Set.Ioo (-ε) ε) t := by
    intro t ht
    have h := hγ t ht
    exact (lc_constraint_hasDerivAt (fun r => (γ r).1) (fun r => (γ r).2.1)
      (fun r => (γ r).2.2.1) (a+b) t
      (scale^2 • jacobiInnerPerturbation a b c (scale • (γ t).1^2) (γ t).2.2.2.1)
      h.fst h.snd.fst h.snd.snd.fst).hasDerivWithinAt
  intro t ht
  have hbnd := (convex_Ioo (-ε) ε).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd (fun s hs => (le_refl ‖(0 : ℝ)‖))
    (show (0 : ℝ) ∈ Set.Ioo (-ε) ε from ⟨neg_neg_of_pos hε, hε⟩) ht
  simp only [norm_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] at hbnd
  linarith

theorem lcThreeBody_local_continuous_flow (a b c scale : ℝ) (s₀ : LCState)
    (hab : a+b ≠ 0)
    (hplus : s₀.2.2.2.1+(a/(a+b)) • (scale • s₀.1^2) ≠ 0)
    (hminus : s₀.2.2.2.1-(b/(a+b)) • (scale • s₀.1^2) ≠ 0) :
    ∃ r > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ Φ : LCState × ℝ → LCState,
      (∀ s ∈ Metric.closedBall s₀ r, Φ (s,0) = s ∧
        ∀ t ∈ Set.Ioo (-ε) ε,
          HasDerivAt (fun u => Φ (s,u)) (lcThreeBodyField a b c scale (Φ (s,t))) t) ∧
      ContinuousOn Φ (Metric.closedBall s₀ r ×ˢ Set.Icc (-ε) ε) := by
  have hf := contDiffAt_lcThreeBodyField (fun _ : LCState => a) (fun _ => b)
    (fun _ => c) (fun _ => scale) id s₀ contDiffAt_const contDiffAt_const
    contDiffAt_const contDiffAt_const contDiffAt_id hab hplus hminus
  have hf1 : ContDiffAt ℝ 1 (lcThreeBodyField a b c scale) s₀ := hf.of_le (by simp)
  obtain ⟨ε,hε,A,r,L,K,hr,hpl⟩ := IsPicardLindelof.of_contDiffAt_one hf1
  obtain ⟨Φ,hΦ,hcont⟩ := (hpl 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  refine ⟨r, by exact_mod_cast hr, ε, hε, Φ, ?_, ?_⟩
  · intro s hs
    refine ⟨(hΦ s hs).1, ?_⟩
    intro t ht
    have hi : t ∈ Set.Ioo (0-ε) (0+ε) := by simpa only [zero_sub,zero_add] using ht
    exact ((hΦ s hs).2 t (Set.Ioo_subset_Icc_self hi)).hasDerivAt (Icc_mem_nhds hi.1 hi.2)
  · simpa only [zero_sub,zero_add] using hcont

end ACS4


