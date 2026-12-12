import ACS4.Model
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section

open Filter Topology Set

namespace ACS4

/-- Interior uniqueness for a vector field that is `C¹` along the solution:
two solutions on an interval that meet once agree throughout. -/
theorem ode_unique_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (Z Z' : ℝ → E) {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo a b)
    (hF : ∀ t ∈ Set.Ioo a b, ContDiffAt ℝ 1 F (Z t))
    (hZ : ∀ t ∈ Set.Ioo a b, HasDerivAt Z (F (Z t)) t)
    (hZ' : ∀ t ∈ Set.Ioo a b, HasDerivAt Z' (F (Z' t)) t)
    (heq : Z t₀ = Z' t₀) : Set.EqOn Z Z' (Set.Ioo a b) := by
  have local_unique : ∀ t ∈ Set.Ioo a b, Z t = Z' t → Z =ᶠ[𝓝 t] Z' := by
    intro t ht he
    obtain ⟨K, S, hS, hLip⟩ := (hF t ht).exists_lipschitzOnWith
    have hnear : Set.Ioo a b ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
    have hmemZ : ∀ᶠ s in 𝓝 t, Z s ∈ S := (hZ t ht).continuousAt hS
    have hmemZ' : ∀ᶠ s in 𝓝 t, Z' s ∈ S := (hZ' t ht).continuousAt (he ▸ hS)
    have h1 : ∀ᶠ s in 𝓝 t, HasDerivAt Z (F (Z s)) s ∧ Z s ∈ S := by
      filter_upwards [hnear, hmemZ] with s hs hm using ⟨hZ s hs, hm⟩
    have h2 : ∀ᶠ s in 𝓝 t, HasDerivAt Z' (F (Z' s)) s ∧ Z' s ∈ S := by
      filter_upwards [hnear, hmemZ'] with s hs hm using ⟨hZ' s hs, hm⟩
    exact ODE_solution_unique_of_eventually (v := fun _ => F) (s := fun _ => S)
      (Filter.Eventually.of_forall (fun _ => hLip)) h1 h2 he
  let I := Set.Ioo a b
  let : PreconnectedSpace I := Subtype.preconnectedSpace isPreconnected_Ioo
  have hcZ : Continuous (fun t : I => Z t) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact (hZ t t.property).continuousAt.comp continuous_subtypeVal.continuousAt
  have hcZ' : Continuous (fun t : I => Z' t) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact (hZ' t t.property).continuousAt.comp continuous_subtypeVal.continuousAt
  have hopen : IsOpen {t : I | Z t = Z' t} := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    exact continuous_subtypeVal.continuousAt (local_unique t t.property ht)
  have hclosed : IsClosed {t : I | Z t = Z' t} := isClosed_eq hcZ hcZ'
  have hall : (Set.univ : Set I) ⊆ {t : I | Z t = Z' t} :=
    isPreconnected_univ.subset_isClopen ⟨hclosed, hopen⟩ ⟨⟨t₀, ht₀⟩, Set.mem_univ _, heq⟩
  intro t ht
  exact hall (Set.mem_univ (⟨t, ht⟩ : I))

/-- Extending a solution by its limit at the left endpoint gives a right derivative there. -/
theorem hasDerivWithinAt_update_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) {a b : ℝ} (hab : a < b) (Z : ℝ → E) (z₀ : E)
    (hFc : ContinuousAt F z₀)
    (hZ : ∀ t ∈ Set.Ioo a b, HasDerivAt Z (F (Z t)) t)
    (hl : Tendsto Z (𝓝[>] a) (𝓝 z₀)) :
    HasDerivWithinAt (Function.update Z a z₀) (F z₀) (Set.Ici a) a := by
  have hfe : ∀ t ∈ Set.Ioo a b, HasDerivAt (Function.update Z a z₀) (F (Z t)) t := by
    intro t ht
    refine (hZ t ht).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht.1] with u hu
    exact Function.update_of_ne (ne_of_gt hu) _ _
  have hev : Function.update Z a z₀ =ᶠ[𝓝[>] a] Z := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact Function.update_of_ne (ne_of_gt hu) _ _
  refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Set.Ioo a b)
    (fun t ht => (hfe t ht).differentiableAt.differentiableWithinAt) ?_
    (Ioo_mem_nhdsGT hab) ?_
  · unfold ContinuousWithinAt
    rw [nhdsWithin_Ioo_eq_nhdsGT hab, Function.update_self]
    exact hl.congr' hev.symm
  · have h1 : (fun x => deriv (Function.update Z a z₀) x) =ᶠ[𝓝[>] a] (fun x => F (Z x)) := by
      filter_upwards [Ioo_mem_nhdsGT hab] with x hx using (hfe x hx).deriv
    exact Tendsto.congr' h1.symm (hFc.tendsto.comp hl)

/-- Uniqueness from a one-sided limit at the left endpoint. -/
theorem ode_unique_right_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) {a b : ℝ} (hab : a < b) (Z Z' : ℝ → E) (z₀ : E)
    (hF₀ : ContDiffAt ℝ 1 F z₀)
    (hF : ∀ t ∈ Set.Ioo a b, ContDiffAt ℝ 1 F (Z t))
    (hZ : ∀ t ∈ Set.Ioo a b, HasDerivAt Z (F (Z t)) t)
    (hZ' : ∀ t ∈ Set.Ioo a b, HasDerivAt Z' (F (Z' t)) t)
    (hl : Tendsto Z (𝓝[>] a) (𝓝 z₀)) (hl' : Tendsto Z' (𝓝[>] a) (𝓝 z₀)) :
    Set.EqOn Z Z' (Set.Ioo a b) := by
  obtain ⟨K, S, hS, hLip⟩ := hF₀.exists_lipschitzOnWith
  have h1 : ∀ᶠ t in 𝓝[>] a, (Z t ∈ S ∧ Z' t ∈ S) ∧ t < b := by
    filter_upwards [hl hS, hl' hS, Ioo_mem_nhdsGT hab] with t h h' ht using ⟨⟨h, h'⟩, ht.2⟩
  obtain ⟨c, hac, hc⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
  have hac : a < c := hac
  set c' := (a + c) / 2 with hc'def
  have hac' : a < c' := by rw [hc'def]; linarith
  have hc'c : c' < c := by rw [hc'def]; linarith
  have hmem : ∀ t, a < t → t < c → (Z t ∈ S ∧ Z' t ∈ S) ∧ t < b := fun t h1 h2 => hc ⟨h1, h2⟩
  have hFc := hF₀.continuousAt
  have hD := hasDerivWithinAt_update_right F hab Z z₀ hFc hZ hl
  have hD' := hasDerivWithinAt_update_right F hab Z' z₀ hFc hZ' hl'
  have hfe : ∀ t ∈ Set.Ioo a b, HasDerivAt (Function.update Z a z₀) (F (Z t)) t := by
    intro t ht
    refine (hZ t ht).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht.1] with u hu
    exact Function.update_of_ne (ne_of_gt hu) _ _
  have hfe' : ∀ t ∈ Set.Ioo a b, HasDerivAt (Function.update Z' a z₀) (F (Z' t)) t := by
    intro t ht
    refine (hZ' t ht).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht.1] with u hu
    exact Function.update_of_ne (ne_of_gt hu) _ _
  have hz₀S : z₀ ∈ S := mem_of_mem_nhds hS
  have hloc : Set.EqOn (Function.update Z a z₀) (Function.update Z' a z₀) (Set.Icc a c') := by
    refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => F) (s := fun _ => S) (K := K)
      (fun _ _ => hLip) ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
    · intro t ht
      rcases eq_or_lt_of_le ht.1 with h | h
      · subst h
        exact hD.continuousWithinAt.mono Set.Icc_subset_Ici_self
      · have := hmem t h (ht.2.trans_lt hc'c)
        exact (hfe t ⟨h, this.2⟩).continuousAt.continuousWithinAt
    · intro t ht
      rcases eq_or_lt_of_le ht.1 with h | h
      · subst h
        simpa using hD
      · have := hmem t h (ht.2.trans hc'c)
        simpa [Function.update_of_ne (ne_of_gt h)] using (hfe t ⟨h, this.2⟩).hasDerivWithinAt
    · intro t ht
      rcases eq_or_lt_of_le ht.1 with h | h
      · subst h; simpa using hz₀S
      · have := hmem t h (ht.2.trans hc'c)
        simpa [Function.update_of_ne (ne_of_gt h)] using this.1.1
    · intro t ht
      rcases eq_or_lt_of_le ht.1 with h | h
      · subst h
        exact hD'.continuousWithinAt.mono Set.Icc_subset_Ici_self
      · have := hmem t h (ht.2.trans_lt hc'c)
        exact (hfe' t ⟨h, this.2⟩).continuousAt.continuousWithinAt
    · intro t ht
      rcases eq_or_lt_of_le ht.1 with h | h
      · subst h
        simpa using hD'
      · have := hmem t h (ht.2.trans hc'c)
        simpa [Function.update_of_ne (ne_of_gt h)] using (hfe' t ⟨h, this.2⟩).hasDerivWithinAt
    · intro t ht
      rcases eq_or_lt_of_le ht.1 with h | h
      · subst h; simpa using hz₀S
      · have := hmem t h (ht.2.trans hc'c)
        simpa [Function.update_of_ne (ne_of_gt h)] using this.1.2
  have hcb : c' < b := (hmem c' hac' hc'c).2
  have hmid : Z c' = Z' c' := by
    have := hloc ⟨hac'.le, le_rfl⟩
    simpa [Function.update_of_ne (ne_of_gt hac')] using this
  exact ode_unique_interior F Z Z' ⟨hac', hcb⟩ hF hZ hZ' hmid

/-- Phase-space field of Newton's equations. -/
def phaseField (m : Mass) (z : State × State) : State × State :=
  (z.2, fun i => force m z.1 i)

theorem contDiffAt_phaseField (m : Mass) {z : State × State} (hz : CollisionFree z.1) :
    ContDiffAt ℝ 1 (phaseField m) z := by
  have hc : ∀ j : Body, ContDiff ℝ 1 (fun w : State × State => w.1 j) :=
    fun j => contDiff_pi.1 contDiff_fst j
  refine ContDiffAt.prodMk contDiffAt_snd ?_
  rw [contDiffAt_pi]
  intro i
  unfold force
  refine ContDiffAt.sum fun j _ => ?_
  by_cases hji : j = i
  · simp only [hji, ite_true]
    exact contDiffAt_const
  · simp only [hji, ite_false]
    have hne : z.1 j - z.1 i ≠ 0 := sub_ne_zero.2 (fun h => hji (hz h))
    have hw : ContDiffAt ℝ 1 (fun w : State × State => w.1 j - w.1 i) z :=
      ((hc j).sub (hc i)).contDiffAt
    have hn : ContDiffAt ℝ 1 (fun w : State × State => ‖w.1 j - w.1 i‖) z :=
      (contDiffAt_norm ℝ hne).comp z hw
    have hn3 : ContDiffAt ℝ 1 (fun w : State × State => ‖w.1 j - w.1 i‖ ^ 3) z := hn.pow 3
    have hnz : ‖z.1 j - z.1 i‖ ^ 3 ≠ 0 := pow_ne_zero 3 (norm_ne_zero_iff.2 hne)
    exact (contDiffAt_const.div hn3 hnz).smul hw

theorem newton_unique_of_right_limit (m : Mass) (q v q' v' : ℝ → State)
    (q₀ v₀ : State) {a b : ℝ} (hab : a < b)
    (h : ∀ t ∈ Set.Ioo a b, ∀ i : Body,
      HasDerivAt (fun s => q s i) (v t i) t ∧
      HasDerivAt (fun s => v s i) (force m (q t) i) t)
    (h' : ∀ t ∈ Set.Ioo a b, ∀ i : Body,
      HasDerivAt (fun s => q' s i) (v' t i) t ∧
      HasDerivAt (fun s => v' s i) (force m (q' t) i) t)
    (_hcf : ∀ t ∈ Set.Ioo a b, CollisionFree (q t))
    (hcf' : ∀ t ∈ Set.Ioo a b, CollisionFree (q' t))
    (hq : Tendsto q (𝓝[>] a) (𝓝 q₀)) (hv : Tendsto v (𝓝[>] a) (𝓝 v₀))
    (hq' : Tendsto q' (𝓝[>] a) (𝓝 q₀)) (hv' : Tendsto v' (𝓝[>] a) (𝓝 v₀))
    (h₀ : CollisionFree q₀) :
    ∀ t ∈ Set.Ioo a b, q' t = q t ∧ v' t = v t := by
  have key : ∀ (q v : ℝ → State),
      (∀ t ∈ Set.Ioo a b, ∀ i : Body,
        HasDerivAt (fun s => q s i) (v t i) t ∧
        HasDerivAt (fun s => v s i) (force m (q t) i) t) →
      ∀ t ∈ Set.Ioo a b, HasDerivAt (fun s => (q s, v s)) (phaseField m (q t, v t)) t := by
    intro q v h t ht
    refine HasDerivAt.prodMk ?_ ?_
    · exact hasDerivAt_pi.2 fun i => (h t ht i).1
    · exact hasDerivAt_pi.2 fun i => (h t ht i).2
  have hmain := ode_unique_right_limit (phaseField m) hab (fun s => (q' s, v' s))
    (fun s => (q s, v s)) (q₀, v₀) (contDiffAt_phaseField m h₀)
    (fun t ht => contDiffAt_phaseField m (hcf' t ht)) (key q' v' h') (key q v h)
    (hq'.prodMk_nhds hv') (hq.prodMk_nhds hv)
  intro t ht
  have := hmain ht
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

theorem tendsto_neg_nhdsGT_nhdsLT (b : ℝ) :
    Tendsto (fun x : ℝ => -x) (𝓝[>] (-b)) (𝓝[<] b) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Tendsto (fun x : ℝ => -x) (𝓝 (-b)) (𝓝 (-(-b))) := continuous_neg.continuousAt.tendsto
    rw [neg_neg] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    show -x < b
    have : -b < x := hx
    linarith

theorem tendsto_neg_nhdsLT_nhdsGT (b : ℝ) :
    Tendsto (fun x : ℝ => -x) (𝓝[<] b) (𝓝[>] (-b)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · exact continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    show -b < -x
    have : x < b := hx
    linarith

theorem newton_unique_of_left_limit (m : Mass) (q v q' v' : ℝ → State)
    (q₀ v₀ : State) {a b : ℝ} (hab : a < b)
    (h : ∀ t ∈ Set.Ioo a b, ∀ i : Body,
      HasDerivAt (fun s => q s i) (v t i) t ∧
      HasDerivAt (fun s => v s i) (force m (q t) i) t)
    (h' : ∀ t ∈ Set.Ioo a b, ∀ i : Body,
      HasDerivAt (fun s => q' s i) (v' t i) t ∧
      HasDerivAt (fun s => v' s i) (force m (q' t) i) t)
    (hcf : ∀ t ∈ Set.Ioo a b, CollisionFree (q t))
    (hcf' : ∀ t ∈ Set.Ioo a b, CollisionFree (q' t))
    (hq : Tendsto q (𝓝[<] b) (𝓝 q₀)) (hv : Tendsto v (𝓝[<] b) (𝓝 v₀))
    (hq' : Tendsto q' (𝓝[<] b) (𝓝 q₀)) (hv' : Tendsto v' (𝓝[<] b) (𝓝 v₀))
    (h₀ : CollisionFree q₀) :
    ∀ t ∈ Set.Ioo a b, q' t = q t ∧ v' t = v t := by
  have rev : ∀ (q v : ℝ → State),
      (∀ t ∈ Set.Ioo a b, ∀ i : Body,
        HasDerivAt (fun s => q s i) (v t i) t ∧
        HasDerivAt (fun s => v s i) (force m (q t) i) t) →
      ∀ t ∈ Set.Ioo (-b) (-a), ∀ i : Body,
        HasDerivAt (fun s => (fun r => q (-r)) s i) ((fun r => -v (-r)) t i) t ∧
        HasDerivAt (fun s => (fun r => -v (-r)) s i)
          (force m ((fun r => q (-r)) t) i) t := by
    intro q v h t ht i
    have ht' : -t ∈ Set.Ioo a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    obtain ⟨h1, h2⟩ := h (-t) ht' i
    have e1 := h1.scomp t (hasDerivAt_neg t)
    have e2 := (h2.scomp t (hasDerivAt_neg t)).neg
    refine ⟨?_, ?_⟩
    · exact e1.congr_deriv (by simp)
    · exact e2.congr_deriv (by simp)
  have hmain := newton_unique_of_right_limit m (fun r => q (-r)) (fun r => -v (-r))
    (fun r => q' (-r)) (fun r => -v' (-r)) q₀ (-v₀) (a := -b) (b := -a) (by linarith)
    (rev q v h) (rev q' v' h')
    (fun t ht => hcf (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    (fun t ht => hcf' (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    (hq.comp (tendsto_neg_nhdsGT_nhdsLT b))
    ((hv.comp (tendsto_neg_nhdsGT_nhdsLT b)).neg)
    (hq'.comp (tendsto_neg_nhdsGT_nhdsLT b))
    ((hv'.comp (tendsto_neg_nhdsGT_nhdsLT b)).neg) h₀
  intro t ht
  have := hmain (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simp only [neg_neg, neg_inj] at this
  exact this

theorem Orbit.eq_of_right_limit {m : Mass} (o : Orbit m) (q' v' : ℝ → State) {a b : ℝ}
    (hab : a < b) (hdom : Set.Ico a b ⊆ o.domain)
    (h' : ∀ t ∈ Set.Ioo a b, ∀ i : Body,
      HasDerivAt (fun s => q' s i) (v' t i) t ∧
      HasDerivAt (fun s => v' s i) (force m (q' t) i) t)
    (hcf' : ∀ t ∈ Set.Ioo a b, CollisionFree (q' t))
    (hq' : Tendsto q' (𝓝[>] a) (𝓝 (o.q a))) (hv' : Tendsto v' (𝓝[>] a) (𝓝 (o.v a))) :
    ∀ t ∈ Set.Ioo a b, q' t = o.q t ∧ v' t = o.v t := by
  have ha : a ∈ o.domain := hdom ⟨le_rfl, hab⟩
  have hcont : ∀ f : ℝ → State, (∀ i, HasDerivAt (fun s => f s i) (o.v a i) a) →
      Tendsto f (𝓝[>] a) (𝓝 (f a)) := by
    intro f hf
    exact (continuousAt_pi.2 fun i => (hf i).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have hq : Tendsto o.q (𝓝[>] a) (𝓝 (o.q a)) := hcont o.q (o.position_deriv a ha)
  have hv : Tendsto o.v (𝓝[>] a) (𝓝 (o.v a)) := by
    exact (continuousAt_pi.2 fun i => (o.velocity_deriv a ha i).continuousAt).tendsto.mono_left
      nhdsWithin_le_nhds
  exact newton_unique_of_right_limit m o.q o.v q' v' (o.q a) (o.v a) hab
    (fun t ht i => ⟨o.position_deriv t (hdom ⟨ht.1.le, ht.2⟩) i,
      o.velocity_deriv t (hdom ⟨ht.1.le, ht.2⟩) i⟩) h'
    (fun t ht => o.noCollision t (hdom ⟨ht.1.le, ht.2⟩)) hcf' hq hv hq' hv'
    (o.noCollision a ha)

theorem Orbit.eq_of_left_limit {m : Mass} (o : Orbit m) (q' v' : ℝ → State) {a b : ℝ}
    (hab : a < b) (hdom : Set.Ioc a b ⊆ o.domain)
    (h' : ∀ t ∈ Set.Ioo a b, ∀ i : Body,
      HasDerivAt (fun s => q' s i) (v' t i) t ∧
      HasDerivAt (fun s => v' s i) (force m (q' t) i) t)
    (hcf' : ∀ t ∈ Set.Ioo a b, CollisionFree (q' t))
    (hq' : Tendsto q' (𝓝[<] b) (𝓝 (o.q b))) (hv' : Tendsto v' (𝓝[<] b) (𝓝 (o.v b))) :
    ∀ t ∈ Set.Ioo a b, q' t = o.q t ∧ v' t = o.v t := by
  have hb : b ∈ o.domain := hdom ⟨hab, le_rfl⟩
  have hq : Tendsto o.q (𝓝[<] b) (𝓝 (o.q b)) :=
    (continuousAt_pi.2 fun i => (o.position_deriv b hb i).continuousAt).tendsto.mono_left
      nhdsWithin_le_nhds
  have hv : Tendsto o.v (𝓝[<] b) (𝓝 (o.v b)) :=
    (continuousAt_pi.2 fun i => (o.velocity_deriv b hb i).continuousAt).tendsto.mono_left
      nhdsWithin_le_nhds
  exact newton_unique_of_left_limit m o.q o.v q' v' (o.q b) (o.v b) hab
    (fun t ht i => ⟨o.position_deriv t (hdom ⟨ht.1, ht.2.le⟩) i,
      o.velocity_deriv t (hdom ⟨ht.1, ht.2.le⟩) i⟩) h'
    (fun t ht => o.noCollision t (hdom ⟨ht.1, ht.2.le⟩)) hcf' hq hv hq' hv'
    (o.noCollision b hb)

end ACS4
