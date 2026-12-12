import ACS4.ParameterizedFlow

noncomputable section
namespace ACS4

def lcReflect (s : LCState) : LCState :=
  (-star s.1,-star s.2.1,s.2.2.1,star s.2.2.2.1,star s.2.2.2.2)

theorem lcReflect_involutive (s : LCState) : lcReflect (lcReflect s) = s := by
  simp [lcReflect]

theorem newtonKernel_conjugate (z : ℂ) : newtonKernel (star z) = star (newtonKernel z) := by
  simp [newtonKernel]

theorem jacobiInnerPerturbation_conjugate (a b c : ℝ) (u y : ℂ) :
    jacobiInnerPerturbation a b c (star u) (star y) = star (jacobiInnerPerturbation a b c u y) := by
  have hp : star y+(a/(a+b)) • star u = star (y+(a/(a+b)) • u) := by simp
  have hm : star y-(b/(a+b)) • star u = star (y-(b/(a+b)) • u) := by simp
  rw [jacobiInnerPerturbation,hp,hm,newtonKernel_conjugate,newtonKernel_conjugate]
  simp [jacobiInnerPerturbation]

theorem jacobiOuterAcceleration_conjugate (a b c : ℝ) (u y : ℂ) :
    jacobiOuterAcceleration a b c (star u) (star y) = star (jacobiOuterAcceleration a b c u y) := by
  have hp : star y+(a/(a+b)) • star u = star (y+(a/(a+b)) • u) := by simp
  have hm : star y-(b/(a+b)) • star u = star (y-(b/(a+b)) • u) := by simp
  rw [jacobiOuterAcceleration,hp,hm,newtonKernel_conjugate,newtonKernel_conjugate]
  simp [jacobiOuterAcceleration]

theorem lcAcceleration_reflect (z f : ℂ) (h : ℝ) :
    lcAcceleration (-star z) h (star f) = -star (lcAcceleration z h f) := by
  simp [lcAcceleration]
  ring

theorem lcEnergyRate_reflect (z w f : ℂ) :
    lcEnergyRate (-star z) (-star w) (star f) = lcEnergyRate z w f := by
  simp only [lcEnergyRate, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- Reflection of the physical plane lifts with a minus sign on Z and W;
this is the branch fixing a reference radial orbit on the imaginary axis. -/
theorem lcThreeBodyField_reflect (a b c scale : ℝ) (s : LCState) :
    lcThreeBodyField a b c scale (lcReflect s) = lcReflect (lcThreeBodyField a b c scale s) := by
  have hu : scale • (-star s.1)^2 = star (scale • s.1^2) := by simp
  have hf : scale^2 • jacobiInnerPerturbation a b c (scale • (-star s.1)^2) (star s.2.2.2.1) =
      star (scale^2 • jacobiInnerPerturbation a b c (scale • s.1^2) s.2.2.2.1) := by
    rw [hu,jacobiInnerPerturbation_conjugate]
    simp
  simp only [lcThreeBodyField,lcReflect]
  rw [hf,lcAcceleration_reflect,lcEnergyRate_reflect,hu,jacobiOuterAcceleration_conjugate]
  simp

theorem lcAdmissible_reflect (p : LCParameters) (s : LCState) :
    LCAdmissible (p,lcReflect s) ↔ LCAdmissible (p,s) := by
  have hu : p.2.2.2 • (-star s.1)^2 = star (p.2.2.2 • s.1^2) := by simp
  have hp : star s.2.2.2.1+(p.1/(p.1+p.2.1)) • star (p.2.2.2 • s.1^2) =
      star (s.2.2.2.1+(p.1/(p.1+p.2.1)) • (p.2.2.2 • s.1^2)) := by simp
  have hm : star s.2.2.2.1-(p.2.1/(p.1+p.2.1)) • star (p.2.2.2 • s.1^2) =
      star (s.2.2.2.1-(p.2.1/(p.1+p.2.1)) • (p.2.2.2 • s.1^2)) := by simp
  simp only [LCAdmissible,lcReflect]
  rw [hu,hp,hm]
  simp only [ne_eq,star_eq_zero]

theorem lcReflect_hasDerivAt (γ : ℝ → LCState) (v : LCState) (t : ℝ)
    (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s => lcReflect (γ s)) (lcReflect v) t := by
  have hz := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hγ.fst
  have hw := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hγ.snd.fst
  have hy := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hγ.snd.snd.snd.fst
  have hp := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hγ.snd.snd.snd.snd
  exact hz.neg.prodMk (hw.neg.prodMk (hγ.snd.snd.fst.prodMk (hy.prodMk hp)))

theorem lc_reflected_solution (p : LCParameters) (γ : ℝ → LCState) (t : ℝ)
    (hγ : HasDerivAt γ (lcParameterizedField p (γ t)) t) :
    HasDerivAt (fun u => lcReflect (γ u))
      (lcParameterizedField p (lcReflect (γ t))) t := by
  rw [lcParameterizedField,lcThreeBodyField_reflect]
  exact lcReflect_hasDerivAt γ _ t hγ

/-- Reflection symmetry of initial data propagates to the actual solutions
by uniqueness; it is not an extra symmetry assumption on the flow map. -/
theorem lc_solutions_reflect (p : LCParameters) (γ η : ℝ → LCState)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo a b)
    (hadm : ∀ t ∈ Set.Ioo a b, LCAdmissible (p,γ t))
    (hγ : ∀ t ∈ Set.Ioo a b, HasDerivAt γ (lcParameterizedField p (γ t)) t)
    (hη : ∀ t ∈ Set.Ioo a b, HasDerivAt η (lcParameterizedField p (η t)) t)
    (hinit : lcReflect (γ t₀) = η t₀) :
    ∀ t ∈ Set.Ioo a b, lcReflect (γ t) = η t :=
  lc_solution_unique_on_interval p (fun t => lcReflect (γ t)) η ht₀
    (fun t ht => (lcAdmissible_reflect p (γ t)).mpr (hadm t ht))
    (fun t ht => lc_reflected_solution p γ t (hγ t ht)) hη hinit

/-- Reflection on the augmented state leaves all mass and scale coordinates
unchanged. Its equivariance holds even before their constancy is extracted. -/
def lcAugmentedReflect (z : LCParameterState) : LCParameterState :=
  (z.1,lcReflect z.2)

theorem lc_augmented_reflected_solution (γ : ℝ → LCParameterState) (t : ℝ)
    (hγ : HasDerivAt γ (lcAugmentedField (γ t)) t) :
    HasDerivAt (fun u => lcAugmentedReflect (γ u))
      (lcAugmentedField (lcAugmentedReflect (γ t))) t := by
  change HasDerivAt (fun u => ((γ u).1,lcReflect (γ u).2))
    (0,lcParameterizedField (γ t).1 (lcReflect (γ t).2)) t
  rw [lcParameterizedField,lcThreeBodyField_reflect]
  exact hγ.fst.prodMk (lcReflect_hasDerivAt (fun u => (γ u).2) _ t hγ.snd)

theorem lc_augmented_solutions_reflect (γ η : ℝ → LCParameterState)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo a b)
    (hadm : ∀ t ∈ Set.Ioo a b, LCAdmissible (γ t))
    (hγ : ∀ t ∈ Set.Ioo a b, HasDerivAt γ (lcAugmentedField (γ t)) t)
    (hη : ∀ t ∈ Set.Ioo a b, HasDerivAt η (lcAugmentedField (η t)) t)
    (hinit : lcAugmentedReflect (γ t₀) = η t₀) :
    ∀ t ∈ Set.Ioo a b, lcAugmentedReflect (γ t) = η t := by
  apply lc_augmented_solution_unique_on_interval (fun t => lcAugmentedReflect (γ t)) η ht₀
  · intro t ht
    exact (lcAdmissible_reflect (γ t).1 (γ t).2).mpr (hadm t ht)
  · exact fun t ht => lc_augmented_reflected_solution γ t (hγ t ht)
  · exact hη
  · exact hinit

theorem lc_augmented_solutions_reflect_on_Icc (γ η : ℝ → LCParameterState)
    {T : ℝ} (hT : 0 < T)
    (hadm : ∀ t ∈ Set.Icc 0 T, LCAdmissible (γ t))
    (hγ : ∀ t ∈ Set.Icc 0 T, HasDerivAt γ (lcAugmentedField (γ t)) t)
    (hη : ∀ t ∈ Set.Icc 0 T, HasDerivAt η (lcAugmentedField (η t)) t)
    (hinit : lcAugmentedReflect (γ 0) = η 0) :
    ∀ t ∈ Set.Icc 0 T, lcAugmentedReflect (γ t) = η t := by
  apply lc_augmented_solution_unique_on_Icc (fun t => lcAugmentedReflect (γ t)) η hT
  · intro t ht
    exact (lcAdmissible_reflect (γ t).1 (γ t).2).mpr (hadm t ht)
  · exact fun t ht => lc_augmented_reflected_solution γ t (hγ t ht)
  · exact hη
  · exact hinit

end ACS4

