import ACS4.Regularity

noncomputable section
namespace ACS4
open scoped ContDiff
open Filter Topology

abbrev LCParameters := ℝ × ℝ × ℝ × ℝ
abbrev LCParameterState := LCParameters × LCState

def lcParameterizedField (p : LCParameters) (s : LCState) : LCState :=
  lcThreeBodyField p.1 p.2.1 p.2.2.1 p.2.2.2 s

/-- Parameters are appended to the dynamical variables with zero velocity. -/
def lcAugmentedField (z : LCParameterState) : LCParameterState :=
  (0, lcParameterizedField z.1 z.2)

def LCAdmissible (z : LCParameterState) : Prop :=
  z.1.1+z.1.2.1 ≠ 0 ∧
  z.2.2.2.2.1+(z.1.1/(z.1.1+z.1.2.1)) • (z.1.2.2.2 • z.2.1^2) ≠ 0 ∧
  z.2.2.2.2.1-(z.1.2.1/(z.1.1+z.1.2.1)) • (z.1.2.2.2 • z.2.1^2) ≠ 0

theorem contDiffAt_lcAugmentedField {z : LCParameterState} (hz : LCAdmissible z) :
    ContDiffAt ℝ ∞ lcAugmentedField z := by
  have hid : ContDiffAt ℝ ∞ (id : LCParameterState → LCParameterState) z := contDiffAt_id
  have hf := contDiffAt_lcThreeBodyField (fun q : LCParameterState => q.1.1)
    (fun q => q.1.2.1) (fun q => q.1.2.2.1) (fun q => q.1.2.2.2) (fun q => q.2) z
    hid.fst.fst hid.fst.snd.fst hid.fst.snd.snd.fst hid.fst.snd.snd.snd hid.snd
    hz.1 hz.2.1 hz.2.2
  exact contDiffAt_const.prodMk hf

/-- One common local flow varies continuously with the masses, spatial
scale, initial regularized state and time. No positivity of the light masses
or of the scale is imposed, so the limiting parameter values are included. -/
theorem lc_joint_local_continuous_flow {z₀ : LCParameterState} (hz₀ : LCAdmissible z₀) :
    ∃ r > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ Φ : LCParameterState × ℝ → LCState,
      (∀ z ∈ Metric.closedBall z₀ r, Φ (z,0) = z.2 ∧
        ∀ t ∈ Set.Ioo (-ε) ε,
          HasDerivAt (fun u => Φ (z,u)) (lcParameterizedField z.1 (Φ (z,t))) t) ∧
      ContinuousOn Φ (Metric.closedBall z₀ r ×ˢ Set.Icc (-ε) ε) := by
  have hf : ContDiffAt ℝ 1 lcAugmentedField z₀ :=
    (contDiffAt_lcAugmentedField hz₀).of_le (by simp)
  obtain ⟨ε,hε,A,r,L,K,hr,hpl⟩ := IsPicardLindelof.of_contDiffAt_one hf
  obtain ⟨Ψ,hΨ,hcont⟩ := (hpl 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have h0 : (0 : ℝ) ∈ Set.Icc (0-ε) (0+ε) := by constructor <;> linarith
  have hparams : ∀ z ∈ Metric.closedBall z₀ (r : ℝ), ∀ t ∈ Set.Icc (0-ε) (0+ε),
      (Ψ (z,t)).1 = z.1 := by
    intro z hz t ht
    have hd : ∀ u ∈ Set.Icc (0-ε) (0+ε),
        HasDerivWithinAt (fun v => (Ψ (z,v)).1) (0 : LCParameters) (Set.Icc (0-ε) (0+ε)) u := by
      intro u hu
      exact ((hΨ z hz).2 u hu).fst
    have hbnd := (convex_Icc (0-ε) (0+ε)).norm_image_sub_le_of_norm_hasDerivWithin_le
      hd (fun u hu => le_refl ‖(0 : LCParameters)‖) h0 ht
    simp only [norm_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] at hbnd
    rw [hbnd, (hΨ z hz).1]
  refine ⟨r, by exact_mod_cast hr, ε, hε, fun zt => (Ψ zt).2, ?_, ?_⟩
  · intro z hz
    refine ⟨congrArg Prod.snd (hΨ z hz).1, ?_⟩
    intro t ht
    have hi : t ∈ Set.Ioo (0-ε) (0+ε) := by simpa only [zero_sub,zero_add] using ht
    have hd := (((hΨ z hz).2 t (Set.Ioo_subset_Icc_self hi)).hasDerivAt
      (Icc_mem_nhds hi.1 hi.2)).snd
    change HasDerivAt (fun u => (Ψ (z,u)).2)
      (lcParameterizedField (Ψ (z,t)).1 (Ψ (z,t)).2) t at hd
    rw [hparams z hz t (Set.Ioo_subset_Icc_self hi)] at hd
    exact hd
  · simpa only [zero_sub,zero_add] using hcont.snd

theorem isOpen_lcAdmissible : IsOpen {z : LCParameterState | LCAdmissible z} := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hid : ContinuousAt (id : LCParameterState → LCParameterState) z := continuousAt_id
  have hsum := hid.fst.fst.add hid.fst.snd.fst
  have ha := hid.fst.fst.div hsum hz.1
  have hb := hid.fst.snd.fst.div hsum hz.1
  have hu := hid.fst.snd.snd.snd.smul (hid.snd.fst.pow 2)
  have hy := hid.snd.snd.snd.snd.fst
  have hp := (hy.add (ha.smul hu)).eventually_ne hz.2.1
  have hm := (hy.sub (hb.smul hu)).eventually_ne hz.2.2
  filter_upwards [hsum.eventually_ne hz.1, hp, hm] with q hq hpq hmq
  exact ⟨hq,hpq,hmq⟩

/-- Continuous local flows stay inside the valid chart near an admissible
initial datum. This fact applies to parameter variation as well as time. -/
theorem lc_flow_eventually_admissible (Φ : LCParameterState × ℝ → LCState)
    {z₀ : LCParameterState} (hz₀ : LCAdmissible z₀)
    (hΦ : ContinuousAt Φ (z₀,0)) (hinit : Φ (z₀,0) = z₀.2) :
    ∀ᶠ zt in 𝓝 (z₀, (0 : ℝ)), LCAdmissible (zt.1.1, Φ zt) := by
  have hp : ContinuousAt (fun zt : LCParameterState × ℝ => (zt.1.1,Φ zt)) (z₀,0) :=
    continuousAt_fst.fst.prodMk hΦ
  have hgood : LCAdmissible (z₀.1,Φ (z₀,0)) := by simpa only [hinit] using hz₀
  exact hp (isOpen_lcAdmissible.mem_nhds hgood)

theorem lc_flow_time_derivative_continuousOn (Φ : LCParameterState × ℝ → LCState)
    {S : Set (LCParameterState × ℝ)} (hΦ : ContinuousOn Φ S)
    (hgood : ∀ zt ∈ S, LCAdmissible (zt.1.1,Φ zt)) :
    ContinuousOn (fun zt => lcParameterizedField zt.1.1 (Φ zt)) S := by
  have hf : ContinuousOn (fun z : LCParameterState => lcParameterizedField z.1 z.2)
      {z | LCAdmissible z} := by
    intro z hz
    exact (contDiffAt_lcAugmentedField hz).continuousAt.snd.continuousWithinAt
  exact hf.comp (continuousOn_fst.fst.prodMk hΦ) hgood

/-- At an admissible base point, nearby solutions and their time derivatives
depend continuously on parameters and initial data. This does not assert
differentiability with respect to those parameters. -/
theorem lc_joint_flow_time_derivative_control {z₀ : LCParameterState}
    (hz₀ : LCAdmissible z₀) :
    ∃ Φ : LCParameterState × ℝ → LCState,
      ContinuousAt Φ (z₀,0) ∧
      ContinuousAt (fun zt => lcParameterizedField zt.1.1 (Φ zt)) (z₀,0) ∧
      ∀ᶠ zt in 𝓝 (z₀,(0 : ℝ)),
        Φ (zt.1,0) = zt.1.2 ∧ LCAdmissible (zt.1.1,Φ zt) ∧
        HasDerivAt (fun t => Φ (zt.1,t)) (lcParameterizedField zt.1.1 (Φ zt)) zt.2 := by
  obtain ⟨r,hr,ε,hε,Φ,hflow,hcont⟩ := lc_joint_local_continuous_flow hz₀
  have hball := Metric.closedBall_mem_nhds z₀ hr
  have hinterval : Set.Icc (-ε) ε ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by linarith) hε
  have hΦ : ContinuousAt Φ (z₀,0) := hcont.continuousAt (prod_mem_nhds hball hinterval)
  have hinit := (hflow z₀ (Metric.mem_closedBall_self hr.le)).1
  have hgood := lc_flow_eventually_admissible Φ hz₀ hΦ hinit
  have hpair : ContinuousAt (fun zt : LCParameterState × ℝ => (zt.1.1,Φ zt)) (z₀,0) :=
    continuousAt_fst.fst.prodMk hΦ
  have hadm : LCAdmissible (z₀.1,Φ (z₀,0)) := by simpa only [hinit] using hz₀
  have hf : ContinuousAt (fun z : LCParameterState => lcParameterizedField z.1 z.2)
      (z₀.1,Φ (z₀,0)) := (contDiffAt_lcAugmentedField hadm).continuousAt.snd
  have hD := hf.comp (f := fun zt : LCParameterState × ℝ => (zt.1.1,Φ zt)) hpair
  refine ⟨Φ,hΦ,?_,?_⟩
  · convert hD using 1
    funext zt; rfl
  have hopen : Set.Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hε
  filter_upwards [prod_mem_nhds hball hopen, hgood] with zt hzt hg
  exact ⟨(hflow zt.1 hzt.1).1,hg,(hflow zt.1 hzt.1).2 zt.2 hzt.2⟩

theorem lc_augmented_solution_local_unique (γ η : ℝ → LCParameterState) {t₀ : ℝ}
    (hadm : LCAdmissible (γ t₀))
    (hγ : ∀ᶠ t in 𝓝 t₀, HasDerivAt γ (lcAugmentedField (γ t)) t)
    (hη : ∀ᶠ t in 𝓝 t₀, HasDerivAt η (lcAugmentedField (η t)) t)
    (heq : γ t₀ = η t₀) : γ =ᶠ[𝓝 t₀] η := by
  have hf : ContDiffAt ℝ 1 lcAugmentedField (γ t₀) :=
    (contDiffAt_lcAugmentedField hadm).of_le (by simp)
  obtain ⟨K,S,hS,hLip⟩ := hf.exists_lipschitzOnWith
  have hcγ := hγ.self_of_nhds.continuousAt
  have hcη := hη.self_of_nhds.continuousAt
  have hmemγ : ∀ᶠ t in 𝓝 t₀, γ t ∈ S := hcγ hS
  have hmemη : ∀ᶠ t in 𝓝 t₀, η t ∈ S := hcη (heq ▸ hS)
  exact ODE_solution_unique_of_eventually (v := fun _ => lcAugmentedField)
    (s := fun _ => S) (Filter.Eventually.of_forall (fun _ => hLip))
    (hγ.and hmemγ) (hη.and hmemη) heq

/-- Two ordinary or regularized solutions that meet agree throughout a
connected open time interval. No single global Lipschitz constant is needed. -/
theorem lc_augmented_solution_unique_on_interval (γ η : ℝ → LCParameterState)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo a b)
    (hadm : ∀ t ∈ Set.Ioo a b, LCAdmissible (γ t))
    (hγ : ∀ t ∈ Set.Ioo a b, HasDerivAt γ (lcAugmentedField (γ t)) t)
    (hη : ∀ t ∈ Set.Ioo a b, HasDerivAt η (lcAugmentedField (η t)) t)
    (heq : γ t₀ = η t₀) : Set.EqOn γ η (Set.Ioo a b) := by
  let I := Set.Ioo a b
  let : PreconnectedSpace I := Subtype.preconnectedSpace isPreconnected_Ioo
  have hcγ : Continuous (fun t : I => γ t) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact (hγ t t.property).continuousAt.comp continuous_subtypeVal.continuousAt
  have hcη : Continuous (fun t : I => η t) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact (hη t t.property).continuousAt.comp continuous_subtypeVal.continuousAt
  have hopen : IsOpen {t : I | γ t = η t} := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have hnearγ : ∀ᶠ u in 𝓝 (t : ℝ), HasDerivAt γ (lcAugmentedField (γ u)) u := by
      filter_upwards [isOpen_Ioo.mem_nhds t.property] with u hu
      exact hγ u hu
    have hnearη : ∀ᶠ u in 𝓝 (t : ℝ), HasDerivAt η (lcAugmentedField (η u)) u := by
      filter_upwards [isOpen_Ioo.mem_nhds t.property] with u hu
      exact hη u hu
    exact continuous_subtypeVal.continuousAt
      (lc_augmented_solution_local_unique γ η (hadm t t.property) hnearγ hnearη ht)
  have hclosed : IsClosed {t : I | γ t = η t} := isClosed_eq hcγ hcη
  have hall : (Set.univ : Set I) ⊆ {t : I | γ t = η t} :=
    isPreconnected_univ.subset_isClopen ⟨hclosed,hopen⟩ ⟨⟨t₀,ht₀⟩,Set.mem_univ _,heq⟩
  intro t ht
  exact hall (Set.mem_univ (⟨t,ht⟩ : I))

theorem lc_solution_unique_on_interval (p : LCParameters) (γ η : ℝ → LCState)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo a b)
    (hadm : ∀ t ∈ Set.Ioo a b, LCAdmissible (p,γ t))
    (hγ : ∀ t ∈ Set.Ioo a b, HasDerivAt γ (lcParameterizedField p (γ t)) t)
    (hη : ∀ t ∈ Set.Ioo a b, HasDerivAt η (lcParameterizedField p (η t)) t)
    (heq : γ t₀ = η t₀) : Set.EqOn γ η (Set.Ioo a b) := by
  have haug := lc_augmented_solution_unique_on_interval (fun t => (p,γ t))
    (fun t => (p,η t)) ht₀ hadm
    (fun t ht => (hasDerivAt_const t p).prodMk (hγ t ht))
    (fun t ht => (hasDerivAt_const t p).prodMk (hη t ht)) (congrArg (Prod.mk p) heq)
  intro t ht
  exact congrArg Prod.snd (haug ht)

/-- Overlapping solution intervals can be joined without adding a matching
derivative assumption: equality at one overlap point and ODE uniqueness
give equality throughout the overlap. -/
theorem lc_augmented_solution_patch (γ η : ℝ → LCParameterState)
    {a b c d t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo a b ∩ Set.Ioo c d)
    (hadm : ∀ t ∈ Set.Ioo a b, LCAdmissible (γ t))
    (hγ : ∀ t ∈ Set.Ioo a b, HasDerivAt γ (lcAugmentedField (γ t)) t)
    (hη : ∀ t ∈ Set.Ioo c d, HasDerivAt η (lcAugmentedField (η t)) t)
    (heq : γ t₀ = η t₀) :
    ∃ ξ : ℝ → LCParameterState,
      Set.EqOn ξ γ (Set.Ioo a b) ∧ Set.EqOn ξ η (Set.Ioo c d) ∧
      ∀ t ∈ Set.Ioo a b ∪ Set.Ioo c d,
        HasDerivAt ξ (lcAugmentedField (ξ t)) t := by
  have hover : Set.EqOn γ η (Set.Ioo (max a c) (min b d)) := by
    apply lc_augmented_solution_unique_on_interval γ η
      ⟨max_lt ht₀.1.1 ht₀.2.1,lt_min ht₀.1.2 ht₀.2.2⟩
    · intro t ht
      exact hadm t ⟨(le_max_left a c).trans_lt ht.1,ht.2.trans_le (min_le_left b d)⟩
    · intro t ht
      exact hγ t ⟨(le_max_left a c).trans_lt ht.1,ht.2.trans_le (min_le_left b d)⟩
    · intro t ht
      exact hη t ⟨(le_max_right a c).trans_lt ht.1,ht.2.trans_le (min_le_right b d)⟩
    · exact heq
  let ξ := (Set.Ioo a b).piecewise γ η
  have hleft : Set.EqOn ξ γ (Set.Ioo a b) := by
    intro t ht
    simp [ξ,Set.piecewise,ht]
  have hright : Set.EqOn ξ η (Set.Ioo c d) := by
    intro t ht
    by_cases h : t ∈ Set.Ioo a b
    · rw [hleft h]
      exact hover ⟨max_lt h.1 ht.1,lt_min h.2 ht.2⟩
    · simp [ξ,Set.piecewise,h]
  refine ⟨ξ,hleft,hright,?_⟩
  intro t ht
  rcases ht with ht | ht
  · have hn : ξ =ᶠ[𝓝 t] γ := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
      exact hleft hu
    rw [hleft ht]
    exact (hγ t ht).congr_of_eventuallyEq hn
  · have hn : ξ =ᶠ[𝓝 t] η := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
      exact hright hu
    rw [hright ht]
    exact (hη t ht).congr_of_eventuallyEq hn

/-- Uniqueness from the left endpoint of a closed interval. A local
Lipschitz neighborhood starts the comparison; open-interval uniqueness
and continuity then carry it to the far endpoint. -/
theorem lc_augmented_solution_unique_on_Icc (γ η : ℝ → LCParameterState) {T : ℝ}
    (hT : 0 < T)
    (hadm : ∀ t ∈ Set.Icc 0 T, LCAdmissible (γ t))
    (hγ : ∀ t ∈ Set.Icc 0 T, HasDerivAt γ (lcAugmentedField (γ t)) t)
    (hη : ∀ t ∈ Set.Icc 0 T, HasDerivAt η (lcAugmentedField (η t)) t)
    (heq : γ 0 = η 0) : Set.EqOn γ η (Set.Icc 0 T) := by
  have hz : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl,hT.le⟩
  have hf : ContDiffAt ℝ 1 lcAugmentedField (γ 0) :=
    (contDiffAt_lcAugmentedField (hadm 0 hz)).of_le (by simp)
  obtain ⟨K,S,hS,hLip⟩ := hf.exists_lipschitzOnWith
  have hmγ : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ S := (hγ 0 hz).continuousAt hS
  have hmη : ∀ᶠ t in 𝓝 (0 : ℝ), η t ∈ S := (hη 0 hz).continuousAt (heq ▸ hS)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hmγ.and hmη)
  let d := min (ε/2) (T/2)
  have hd : 0 < d := lt_min (half_pos hε) (half_pos hT)
  have hdε : d < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hdT : d < T := (min_le_right _ _).trans_lt (half_lt_self hT)
  have hsub : Set.Icc 0 d ⊆ Set.Icc 0 T := fun t ht => ⟨ht.1,ht.2.trans hdT.le⟩
  have hmem : ∀ t ∈ Set.Icc 0 d, γ t ∈ S ∧ η t ∈ S := by
    intro t ht
    apply hball
    simpa only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg ht.1]
      using ht.2.trans_lt hdε
  have hlocal : Set.EqOn γ η (Set.Icc 0 d) :=
    ODE_solution_unique_of_mem_Icc_right (v := fun _ => lcAugmentedField) (s := fun _ => S)
      (fun _ _ => hLip)
      (fun t ht => (hγ t (hsub ht)).continuousAt.continuousWithinAt)
      (fun t ht => (hγ t (hsub (Set.Ico_subset_Icc_self ht))).hasDerivWithinAt)
      (fun t ht => (hmem t (Set.Ico_subset_Icc_self ht)).1)
      (fun t ht => (hη t (hsub ht)).continuousAt.continuousWithinAt)
      (fun t ht => (hη t (hsub (Set.Ico_subset_Icc_self ht))).hasDerivWithinAt)
      (fun t ht => (hmem t (Set.Ico_subset_Icc_self ht)).2) heq
  have hopen : Set.EqOn γ η (Set.Ioo 0 T) :=
    lc_augmented_solution_unique_on_interval γ η (t₀ := d) ⟨hd,hdT⟩
      (fun t ht => hadm t (Set.Ioo_subset_Icc_self ht))
      (fun t ht => hγ t (Set.Ioo_subset_Icc_self ht))
      (fun t ht => hη t (Set.Ioo_subset_Icc_self ht)) (hlocal ⟨hd.le,le_rfl⟩)
  have hcγ : ContinuousOn γ (Set.Icc 0 T) := fun t ht => (hγ t ht).continuousAt.continuousWithinAt
  have hcη : ContinuousOn η (Set.Icc 0 T) := fun t ht => (hη t ht).continuousAt.continuousWithinAt
  have hclosed := isClosed_Icc.isClosed_eq hcγ hcη
  have hcl : closure (Set.Ioo 0 T) ⊆ {t | t ∈ Set.Icc 0 T ∧ γ t = η t} :=
    closure_minimal (fun t ht => ⟨Set.Ioo_subset_Icc_self ht,hopen ht⟩) hclosed
  rw [closure_Ioo hT.ne] at hcl
  exact fun t ht => (hcl ht).2

end ACS4



