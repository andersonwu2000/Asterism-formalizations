import ACS4.Events
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Data.Finset.Sort

noncomputable section
namespace ACS4
open Set Filter Topology

/-- An analytic distance difference is either identically zero or has only
finitely many zeros on the compact interval, including its endpoints. -/
theorem analytic_interval_zero_dichotomy {f : ℝ → ℝ} {a b : ℝ}
    (hf : AnalyticOnNhd ℝ f (Icc a b)) :
    EqOn f 0 (Icc a b) ∨ {t ∈ Icc a b | f t = 0}.Finite := by
  rcases hf.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_Icc with h | h
  · exact Or.inl h
  · right
    have heq : {t ∈ Icc a b | f t = 0} = Icc a b \ {t | f t ≠ 0} := by
      ext t
      simp
    rw [heq]
    exact isCompact_Icc.finite_sdiff_of_mem_codiscreteWithin h

/-- Between consecutive zeros, a continuous distance difference has a fixed
weak sign on the closed segment; equality is allowed at the switching times. -/
theorem fixed_sign_between_zeros {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b))
    (hz : ∀ t ∈ Ioo a b, f t ≠ 0) :
    (∀ t ∈ Icc a b, f t ≤ 0) ∨ (∀ t ∈ Icc a b, 0 ≤ f t) := by
  by_cases h : ∀ t ∈ Icc a b, f t ≤ 0
  · exact Or.inl h
  · right
    push Not at h
    obtain ⟨x, hx, hpos⟩ := h
    intro y hy
    by_contra hnonneg
    have hneg : f y < 0 := lt_of_not_ge hnonneg
    rcases le_total x y with hxy | hyx
    · obtain ⟨t, ht, heq⟩ := intermediate_value_Ioo' hxy
        (hf.mono (Icc_subset_Icc hx.1 hy.2)) ⟨hneg, hpos⟩
      exact hz t ⟨hx.1.trans_lt ht.1, ht.2.trans_le hy.2⟩ heq
    · obtain ⟨t, ht, heq⟩ := intermediate_value_Ioo hyx
        (hf.mono (Icc_subset_Icc hy.1 hx.2)) ⟨hneg, hpos⟩
      exact hz t ⟨hy.1.trans_lt ht.1, ht.2.trans_le hx.2⟩ heq

/-- Sorting the zeros together with the two endpoints gives consecutive
zero-free intervals. No bound on the number of zeros is required. -/
theorem finite_zero_partition {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hz : {t ∈ Icc a b | f t = 0}.Finite) :
    ∃ n : ℕ, ∃ time : Fin (n+1) → ℝ, 0 < n ∧ StrictMono time ∧
      time 0 = a ∧ time (Fin.last n) = b ∧
      (∀ i, time i ∈ Icc a b) ∧
      ∀ i : Fin n, ∀ t ∈ Ioo (time i.castSucc) (time i.succ), f t ≠ 0 := by
  classical
  let s := insert a (insert b hz.toFinset)
  have ha : a ∈ s := by simp [s]
  have hb : b ∈ s := by simp [s]
  have hmem : ∀ x ∈ s, x ∈ Icc a b := by
    intro x hx
    simp only [s, Finset.mem_insert, Set.Finite.mem_toFinset, mem_ofPred_eq] at hx
    rcases hx with rfl | rfl | hx
    · exact ⟨le_rfl, hab.le⟩
    · exact ⟨hab.le, le_rfl⟩
    · exact hx.1
  have hcard : 0 < s.card := Finset.card_pos.mpr ⟨a, ha⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hcard)
  let time := s.orderEmbOfFin hn
  have htime : ∀ i, time i ∈ Icc a b :=
    fun i => hmem _ (s.orderEmbOfFin_mem hn i)
  have haindex : ∃ i, time i = a := by
    change a ∈ Set.range time
    rw [Finset.range_orderEmbOfFin]
    exact ha
  have hbindex : ∃ i, time i = b := by
    change b ∈ Set.range time
    rw [Finset.range_orderEmbOfFin]
    exact hb
  have hfirst : time 0 = a := by
    obtain ⟨i, hi⟩ := haindex
    exact le_antisymm ((time.monotone (Fin.zero_le i)).trans_eq hi) (htime 0).1
  have hlast : time (Fin.last n) = b := by
    obtain ⟨i, hi⟩ := hbindex
    exact le_antisymm (htime _).2 (hi ▸ time.monotone (Fin.le_last i))
  have hnpos : 0 < n := by
    by_contra h
    have hnzero : n = 0 := by omega
    have heq : (0 : Fin (n+1)) = Fin.last n := by apply Fin.ext; simp [hnzero]
    have : a = b := hfirst.symm.trans ((congrArg time heq).trans hlast)
    exact (ne_of_lt hab) this
  refine ⟨n, time, hnpos, time.strictMono, hfirst, hlast, htime, ?_⟩
  intro i t ht heq
  have hts : t ∈ s := by
    apply Finset.mem_insert_of_mem
    apply Finset.mem_insert_of_mem
    exact hz.mem_toFinset.mpr ⟨⟨(htime _).1.trans ht.1.le,
      ht.2.le.trans (htime _).2⟩, heq⟩
  have hidx : ∃ j, time j = t := by
    change t ∈ Set.range time
    rw [Finset.range_orderEmbOfFin]
    exact hts
  obtain ⟨j, hj⟩ := hidx
  have hlo : i.castSucc < j := (time.lt_iff_lt).mp (hj ▸ ht.1)
  have hhi : j < i.succ := (time.lt_iff_lt).mp (hj ▸ ht.2)
  have hlow : i.val < j.val := hlo
  have hhigh : j.val < i.val+1 := hhi
  omega

def Orbit.distanceDifference {m : Mass} (o : Orbit m) (t : ℝ) : ℝ :=
  ‖o.q t 0-o.q t 1‖^2-‖o.q t 2-o.q t 1‖^2

theorem Orbit.continuousOn_distanceDifference {m : Mass} (o : Orbit m) :
    ContinuousOn o.distanceDifference o.domain := by
  intro t ht
  exact (((o.relative_position_deriv ht 0 1).continuousAt.norm.pow 2).sub
    ((o.relative_position_deriv ht 2 1).continuousAt.norm.pow 2)).continuousWithinAt

theorem Orbit.distanceDifference_nonpos_iff {m : Mass} (o : Orbit m) (t : ℝ) :
    o.distanceDifference t ≤ 0 ↔ o.nearestAt .A t := by
  change _ - _ ≤ 0 ↔ _ ≤ _
  rw [sub_nonpos]
  exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)

theorem Orbit.distanceDifference_nonneg_iff {m : Mass} (o : Orbit m) (t : ℝ) :
    0 ≤ o.distanceDifference t ↔ o.nearestAt .C t := by
  change 0 ≤ _ - _ ↔ _ ≤ _
  rw [sub_nonneg]
  exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)

/-- A zero-free interior supplies the fixed-nearest input required by the
cone propagation theorem, with no transversality assumption at the ends. -/
theorem Orbit.nearest_side_between_zeros {m : Mass} (o : Orbit m) {a b : ℝ}
    (hdom : Icc a b ⊆ o.domain)
    (hz : ∀ t ∈ Ioo a b, o.distanceDifference t ≠ 0) :
    ∃ side : NearestSide, ∀ t ∈ Icc a b, o.nearestAt side t := by
  rcases fixed_sign_between_zeros (o.continuousOn_distanceDifference.mono hdom) hz with h | h
  · exact ⟨.A, fun t ht => (o.distanceDifference_nonpos_iff t).mp (h t ht)⟩
  · exact ⟨.C, fun t ht => (o.distanceDifference_nonneg_iff t).mp (h t ht)⟩

/-- The analytic hypothesis is explicit: this theorem constructs the
partition, but does not assert analytic regularity of Newtonian solutions. -/
theorem Orbit.analytic_nearest_partition {m : Mass} (o : Orbit m) {a b : ℝ}
    (hab : a < b) (hdom : Icc a b ⊆ o.domain)
    (han : AnalyticOnNhd ℝ o.distanceDifference (Icc a b)) :
    ∃ n : ℕ, ∃ time : Fin (n+1) → ℝ, ∃ side : Fin n → NearestSide,
      0 < n ∧ StrictMono time ∧ time 0 = a ∧ time (Fin.last n) = b ∧
      (∀ i, time i ∈ Icc a b) ∧
      ∀ i : Fin n, ∀ t ∈ Icc (time i.castSucc) (time i.succ), o.nearestAt (side i) t := by
  rcases analytic_interval_zero_dichotomy han with heq | hfin
  · refine ⟨1, ![a,b], fun _ => .A, by decide, ?_, rfl, rfl, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i
      fin_cases i <;> simp [hab.le]
    · intro i t ht
      fin_cases i
      exact (o.distanceDifference_nonpos_iff t).mp (le_of_eq (heq ht))
  · obtain ⟨n, time, hn, hmono, hfirst, hlast, htime, hz⟩ := finite_zero_partition hab hfin
    have hsegments : ∀ i : Fin n, ∃ side : NearestSide,
        ∀ t ∈ Icc (time i.castSucc) (time i.succ), o.nearestAt side t := by
      intro i
      exact o.nearest_side_between_zeros
        (fun t ht => hdom ⟨(htime _).1.trans ht.1, ht.2.trans (htime _).2⟩) (hz i)
    choose side hside using hsegments
    exact ⟨n, time, side, hn, hmono, hfirst, hlast, htime, hside⟩

/-- Analytic distance difference supplies all partitions needed for cone
propagation on a compact ordinary segment. -/
theorem Orbit.analytic_cone_angle_bound {m : Mass} (o : Orbit m) (hm : PositiveMass m)
    (ha4 : m 0/(m 0+m 1) ≤ 1/4) (hc4 : m 2/(m 2+m 1) ≤ 1/4)
    {a b : ℝ} (hab : a < b) (hdom : Icc a b ⊆ o.domain)
    (han : AnalyticOnNhd ℝ o.distanceDifference (Icc a b))
    (hcross : ∀ t ∈ Icc a b,
      cross (components (o.q t 0-o.q t 1)) (components (o.q t 2-o.q t 1)) < 0)
    (initial : NearestSide) (hnear : o.nearestAt initial a)
    (hstart : o.coneAt initial a) :
    ∀ t ∈ Ioc a b, o.angularSeparation t < Real.pi/4 := by
  obtain ⟨n,time,side,hn,hmono,hfirst,hlast,htime,hside⟩ :=
    o.analytic_nearest_partition hab hdom han
  let tn : ℕ → ℝ := fun i => if hi : i < n+1 then time ⟨i,hi⟩ else b
  let sn : ℕ → NearestSide := fun i => if hi : i < n then side ⟨i,hi⟩ else initial
  have htn0 : tn 0 = a := by simpa [tn] using hfirst
  have htnn : tn n = b := by simpa [tn, Fin.last] using hlast
  have htn : ∀ i ≤ n, tn i ∈ Icc a b := by
    intro i hi
    simpa only [tn, dite_eq_left (show i < n+1 by omega)] using htime ⟨i,by omega⟩
  have hstep : ∀ i < n, tn i < tn (i+1) := by
    intro i hi
    simpa only [tn, dite_eq_left (show i < n+1 by omega), dite_eq_left (show i+1 < n+1 by omega)] using
      hmono (show (⟨i,by omega⟩ : Fin (n+1)) < ⟨i+1,by omega⟩ from Nat.lt_succ_self i)
  have hsegment : ∀ i < n, Icc (tn i) (tn (i+1)) ⊆ Icc a b := by
    intro i hi t ht
    exact ⟨(htn i (by omega)).1.trans ht.1, ht.2.trans (htn (i+1) (by omega)).2⟩
  have hnearseg : ∀ i < n, ∀ t ∈ Icc (tn i) (tn (i+1)), o.nearestAt (sn i) t := by
    intro i hi
    simpa only [tn, sn, dite_eq_left hi, dite_eq_left (show i < n+1 by omega), dite_eq_left (show i+1 < n+1 by omega),
      Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ] using hside ⟨i,hi⟩
  have hfuture : ∀ᶠ t in 𝓝[Ioi (tn 0)] (tn 0), o.nearestAt (sn 0) t := by
    filter_upwards [Ioo_mem_nhdsGT (hstep 0 hn)] with t ht
    exact hnearseg 0 hn t ⟨ht.1.le, ht.2.le⟩
  have hlaunch : o.coneAt (sn 0) (tn 0) := by
    apply o.transfer_side hm ha4 hc4 initial (sn 0)
    · exact hdom (htn 0 (by omega))
    · rwa [htn0]
    · exact hnearseg 0 hn _ ⟨le_rfl,(hstep 0 hn).le⟩
    · exact hfuture
    · exact hcross _ (htn 0 (by omega))
    · rwa [htn0]
  have hbound := o.finite_chain_angle_bound hm ha4 hc4 n tn sn hstep
    (fun i hi => (hsegment i hi).trans hdom) hnearseg
    (fun i hi t ht => hcross t (hsegment i hi ht)) hlaunch
  simpa only [htn0, htnn] using hbound

/-- The limiting syzygy need not have nonzero oriented area: control is
propagated on compact truncations and passed to the endpoint by continuity. -/
theorem Orbit.analytic_cone_excludes_middle_endpoint {m : Mass} (o : Orbit m)
    (hm : PositiveMass m)
    (ha4 : m 0/(m 0+m 1) ≤ 1/4) (hc4 : m 2/(m 2+m 1) ≤ 1/4)
    {a b : ℝ} (hab : a < b) (hdom : Icc a b ⊆ o.domain)
    (han : AnalyticOnNhd ℝ o.distanceDifference (Ico a b))
    (hcross : ∀ t ∈ Ico a b,
      cross (components (o.q t 0-o.q t 1)) (components (o.q t 2-o.q t 1)) < 0)
    (initial : NearestSide) (hnear : o.nearestAt initial a)
    (hstart : o.coneAt initial a) : ¬ Middle (o.q b) 1 := by
  apply o.not_middle_one_at_controlled_endpoint hab (hdom ⟨hab.le, le_rfl⟩)
  intro t ht
  have hsub : Icc a t ⊆ Ico a b := fun s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
  exact (o.analytic_cone_angle_bound hm ha4 hc4 ht.1
    (fun s hs => hdom ⟨hs.1, hs.2.trans ht.2.le⟩)
    (han.mono hsub) (fun s hs => hcross s (hsub hs))
    initial hnear hstart t ⟨ht.1, le_rfl⟩).le

end ACS4


