import ACS12.LargeMass
import ACS12.Barycenter
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! The global upper bound for the relative mass. -/

section FiniteUnimodalCapacity

namespace ACS12.HighCurrent

open Finset Set MeasureTheory

theorem finite_unimodal_capacity {ι : Type*} [DecidableEq ι]
    (t w : ι → ℝ) (S : Finset ι) {a b M : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hM : 0 ≤ M) (hCont : ContinuousOn f (Icc a b))
    (hPos : ∀ x ∈ Icc a b, 0 ≤ f x) (hPeak : ∀ x ∈ Icc a b, f x ≤ M)
    (hMin : ∀ {x y z : ℝ}, x ∈ Icc a b → z ∈ Icc a b →
      x ≤ y → y ≤ z → min (f x) (f z) ≤ f y)
    (hw : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ 1)
    (hDom : ∀ i ∈ S, t i ∈ Icc a b)
    (hSep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → w i ≤ |t i - t j|) :
    (∑ i ∈ S, w i * f (t i)) ≤ M + ∫ x in a..b, f x := by
  have hInt {c d : ℝ} (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) :
      IntervalIntegrable f volume c d :=
    (hCont.mono (by
      intro x hx
      rcases mem_uIcc.mp hx with hx | hx
      · exact ⟨hc.1.trans hx.1,hx.2.trans hd.2⟩
      · exact ⟨hd.1.trans hx.1,hx.2.trans hc.2⟩)).intervalIntegrable
  have hNon {c d : ℝ} (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) (hcd : c ≤ d) :
      0 ≤ ∫ x in c..d, f x :=
    intervalIntegral.integral_nonneg hcd (fun x hx => hPos x ⟨hc.1.trans hx.1,hx.2.trans hd.2⟩)
  suffices hAll : ∀ T : Finset ι, T ⊆ S → ∀ c d : ℝ,
      c ∈ Icc a b → d ∈ Icc a b → c ≤ d →
      (∀ i ∈ T, t i ∈ Icc c d) →
      (∑ i ∈ T, w i * f (t i)) ≤ M + ∫ x in c..d, f x by
    exact hAll S Finset.Subset.rfl a b ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab hDom
  intro T
  induction T using Finset.strongInductionOn
  rename_i T ih
  intro hTS c d hc hd hcd hBounds
  by_cases hT : T.Nonempty
  · obtain ⟨i,hi,hiMin⟩ := T.exists_min_image t hT
    obtain ⟨k,hk,hkMax⟩ := T.exists_max_image t hT
    by_cases hTail : (T.erase i).Nonempty
    · by_cases hEnds : f (t i) ≤ f (t k)
      · obtain ⟨j,hj,hjMin⟩ := (T.erase i).exists_min_image t hTail
        have hjT := mem_of_mem_erase hj
        have hji := (mem_erase.mp hj).1
        have hij : t i ≤ t j := hiMin j hjT
        have hTermBound := hSep i (hTS hi) j (hTS hjT) hji.symm
        rw [abs_of_nonpos (sub_nonpos.mpr hij),neg_sub] at hTermBound
        have hCell : w i * f (t i) ≤ ∫ x in t i..t j, f x := by
          have hLower := intervalIntegral.integral_mono_on hij (intervalIntegrable_const (c := f (t i)))
            (hInt (hDom i (hTS hi)) (hDom j (hTS hjT))) (fun x hx => by
              have h := hMin (hDom i (hTS hi)) (hDom k (hTS hk)) hx.1
                (hx.2.trans (hkMax j hjT))
              simpa only [min_eq_left hEnds] using h)
          rw [intervalIntegral.integral_const,smul_eq_mul] at hLower
          exact (mul_le_mul_of_nonneg_right hTermBound (hPos _ (hDom i (hTS hi)))).trans hLower
        have hRest := ih (T.erase i) (erase_ssubset hi)
          (fun z hz => hTS (mem_of_mem_erase hz)) (t j) d
          (hDom j (hTS hjT)) hd (hBounds j hjT).2
          (fun z hz => ⟨hjMin z hz,(hBounds z (mem_of_mem_erase hz)).2⟩)
        have hSplit₁ := intervalIntegral.integral_add_adjacent_intervals
          (hInt hc (hDom i (hTS hi))) (hInt (hDom i (hTS hi)) (hDom j (hTS hjT)))
        have hSplit₂ := intervalIntegral.integral_add_adjacent_intervals
          (hInt hc (hDom j (hTS hjT))) (hInt (hDom j (hTS hjT)) hd)
        have hExtra := hNon hc (hDom i (hTS hi)) (hBounds i hi).1
        rw [← sum_erase_add T (fun z => w z * f (t z)) hi]
        linarith only [hCell,hRest,hSplit₁,hSplit₂,hExtra]
      · have hki : k ≠ i := by intro h; exact hEnds (by rw [h])
        have hErase : (T.erase k).Nonempty := ⟨i,mem_erase.mpr ⟨hki.symm,hi⟩⟩
        obtain ⟨j,hj,hjMax⟩ := (T.erase k).exists_max_image t hErase
        have hjT := mem_of_mem_erase hj
        have hjk := (mem_erase.mp hj).1
        have hjk' : t j ≤ t k := hkMax j hjT
        have hTermBound := hSep k (hTS hk) j (hTS hjT) hjk.symm
        rw [abs_of_nonneg (sub_nonneg.mpr hjk')] at hTermBound
        have hCell : w k * f (t k) ≤ ∫ x in t j..t k, f x := by
          have hLower := intervalIntegral.integral_mono_on hjk' (intervalIntegrable_const (c := f (t k)))
            (hInt (hDom j (hTS hjT)) (hDom k (hTS hk))) (fun x hx => by
              have h := hMin (hDom i (hTS hi)) (hDom k (hTS hk))
                ((hiMin j hjT).trans hx.1) hx.2
              simpa only [min_eq_right (le_of_not_ge hEnds)] using h)
          rw [intervalIntegral.integral_const,smul_eq_mul] at hLower
          exact (mul_le_mul_of_nonneg_right hTermBound (hPos _ (hDom k (hTS hk)))).trans hLower
        have hRest := ih (T.erase k) (erase_ssubset hk)
          (fun z hz => hTS (mem_of_mem_erase hz)) c (t j)
          hc (hDom j (hTS hjT)) (hBounds j hjT).1
          (fun z hz => ⟨(hBounds z (mem_of_mem_erase hz)).1,hjMax z hz⟩)
        have hSplit₁ := intervalIntegral.integral_add_adjacent_intervals
          (hInt hc (hDom j (hTS hjT))) (hInt (hDom j (hTS hjT)) (hDom k (hTS hk)))
        have hSplit₂ := intervalIntegral.integral_add_adjacent_intervals
          (hInt hc (hDom k (hTS hk))) (hInt (hDom k (hTS hk)) hd)
        have hExtra := hNon (hDom k (hTS hk)) hd (hBounds k hk).2
        rw [← sum_erase_add T (fun z => w z * f (t z)) hk]
        linarith only [hCell,hRest,hSplit₁,hSplit₂,hExtra]
    · have hEmpty : T.erase i = ∅ := not_nonempty_iff_eq_empty.mp hTail
      rw [← sum_erase_add T (fun z => w z * f (t z)) hi,hEmpty,sum_empty,zero_add]
      have hOne := mul_le_mul_of_nonneg_right (hw i (hTS hi)).2 (hPos _ (hDom i (hTS hi)))
      have hHeight := hPeak _ (hDom i (hTS hi))
      have hExtra := hNon hc hd hcd
      linarith only [hOne,hHeight,hExtra]
  · have hEmpty : T = ∅ := not_nonempty_iff_eq_empty.mp hT
    rw [hEmpty,sum_empty]
    exact add_nonneg hM (hNon hc hd hcd)

end ACS12.HighCurrent

end FiniteUnimodalCapacity

section HighCrossCutGeometry

namespace ACS12.HighCurrent

theorem cutIndicator_zero_or_one (a b t : ℝ) :
    cutIndicator a b t = 0 ∨ cutIndicator a b t = 1 := by
  unfold cutIndicator
  split_ifs <;> norm_num at * <;> try linarith

theorem crossing_cut_halfArcs {n : ℕ} (a : Fin n → ℝ) (ha : StrictMono a)
    (ha₀ : ∀ i, 0 ≤ a i) (haπ : ∀ i, a i < 2 * Real.pi)
    {o i j : Fin n} (hio : i ≠ o) (hjo : j ≠ o) (hij : i ≠ j)
    (hShort : halfArc a i j < Real.pi / 2)
    (hCut : cutIndicator (a i) (a j) (a o) = 1) :
    Real.pi / 2 < halfArc a o i ∧ halfArc a o j < Real.pi / 2 ∧
      halfArc a i j = (Real.pi - halfArc a o i) + halfArc a o j := by
  have hi₀ := ha₀ i
  have hj₀ := ha₀ j
  have ho₀ := ha₀ o
  have hiπ := haπ i
  have hjπ := haπ j
  have hoπ := haπ o
  unfold cutIndicator at hCut
  simp only [ha.le_iff_le,ha.lt_iff_lt] at hCut
  rcases lt_or_gt_of_ne hio with hi | hi
  all_goals have hai := ha hi
  all_goals rcases lt_or_gt_of_ne hjo with hj | hj
  all_goals have haj := ha hj
  all_goals rcases lt_or_gt_of_ne hij with hi_j | hi_j
  all_goals have haij := ha hi_j
  all_goals unfold halfArc at hShort ⊢
  all_goals split_ifs at hCut hShort ⊢ <;> norm_num at hCut <;> try omega
  all_goals refine ⟨?_,?_,?_⟩ <;> linarith

end ACS12.HighCurrent

end HighCrossCutGeometry

section PowerConvex

namespace ACS12

open Set

theorem negativePower_convex {s : ℝ} (hs : 0 < s) :
    ConvexOn ℝ (Ioi 0) (fun x : ℝ => x ^ (-s)) := by
  have h₁ (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun x : ℝ => x ^ (-s)) (-s * x ^ (-s - 1)) x := by
    simpa only [id_eq,one_mul,mul_one] using
      (hasDerivAt_id x).rpow_const (p := -s) (Or.inl hx.ne')
  have h₂ (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun x : ℝ => -s * x ^ (-s - 1)) ((s * (s + 1)) * x ^ (-s - 2)) x := by
    refine ((((hasDerivAt_id x).rpow_const (p := -s - 1) (Or.inl hx.ne')).const_mul (-s))).congr_deriv ?_
    simp only [id_eq,show -s - 1 - 1 = -s - 2 by ring]
    ring
  exact convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi _)
    (fun x hx => (h₁ x hx).continuousAt.continuousWithinAt)
    (fun x hx => (h₁ x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => (h₂ x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => by have hx₀ : 0 < x := interior_subset hx; positivity)

end ACS12

end PowerConvex

section HighMinimumJensen

namespace ACS12.Configuration

open Finset Pressure
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {p : ℝ} (F : ACS12.Configuration n p)

theorem radialUnitSource_minimum_Jensen (hn : 2 ≤ n) (hp : 0 < p) (o i : Fin n) :
    let G := F.radialUnitSource hn o
    let M := massTotal G.mass
    let t := M - G.mass i
    t * (2 * t / M) ^ (p / 2) ≤ (2 * G.radius) ^ p := by
  let G := F.radialUnitSource hn o
  let M := massTotal G.mass
  let t := M - G.mass i
  let s := p / 2
  have hM : 0 < M := massTotal_pos (by omega) G.mass_pos
  have ht : 0 < t := sub_pos.mpr (massTotal_gt_mass hn G.mass_pos i)
  have hs : 0 < s := by unfold s; positivity
  have hRoot : G.mass o = 1 := F.radialUnitSource_root hn o
  have hOutside : ∑ j ∈ univ.erase i, G.mass j = t := sum_erase_eq_sub (mem_univ i)
  have hMoment : ∑ j ∈ univ.erase i, G.mass j * G.diameterChordSq i j = M / 2 := by
    have h := G.diameterChordSq_centered_sum o i
    simpa only [hRoot,div_one] using h
  have hLevel : 2 * G.coefficient * G.radius ^ 2 = 1 := by
    rw [← G.radial_row i]
    exact F.radialUnitSource_radial hn hp o i
  have hRadial : ∑ j ∈ univ.erase i, G.mass j * G.diameterChordSq i j ^ (-s) = (2 * G.radius) ^ p := by
    have h := G.diameterChordSq_radial_sum o i
    simpa only [hRoot,div_one,hLevel,mul_one,s] using h
  let w (j : Fin n) := G.mass j / t
  have hW : ∑ j ∈ univ.erase i, w j = 1 := by
    unfold w
    rw [← sum_div,hOutside,div_self ht.ne']
  have hJ := (negativePower_convex hs).map_sum_le (t := univ.erase i) (w := w)
    (p := fun j => G.diameterChordSq i j)
    (fun j _ => div_nonneg (G.mass_pos j).le ht.le) hW
    (fun j hj => Set.mem_Ioi.mpr (G.diameterChordSq_pos (mem_erase.mp hj).1))
  simp only [smul_eq_mul] at hJ
  have hMean : (∑ j ∈ univ.erase i, w j * G.diameterChordSq i j) = M / 2 / t := by
    have hE (j : Fin n) : w j * G.diameterChordSq i j = (G.mass j * G.diameterChordSq i j) / t := by
      unfold w
      ring
    simp_rw [hE,← sum_div,hMoment]
  have hValue : (∑ j ∈ univ.erase i, w j * G.diameterChordSq i j ^ (-s)) = (2 * G.radius) ^ p / t := by
    have hE (j : Fin n) : w j * G.diameterChordSq i j ^ (-s) =
        (G.mass j * G.diameterChordSq i j ^ (-s)) / t := by unfold w; ring
    simp_rw [hE,← sum_div,hRadial]
  rw [hMean,hValue,Real.rpow_neg (by positivity),← Real.inv_rpow (by positivity),
    show (M / 2 / t)⁻¹ = 2 * t / M by field_simp [hM.ne',ht.ne']] at hJ
  have h := (le_div_iff₀ ht).mp hJ
  nlinarith only [h]

end ACS12.Configuration

end HighMinimumJensen

section HighDirectRowRadius

namespace ACS12.Configuration
open Finset Pressure
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {p : ℝ} (F : ACS12.Configuration n p)

theorem radialUnitSource_row_moment_radius (hn : 2 ≤ n) (hp : 0 < p) (o i : Fin n) :
    let G := F.radialUnitSource hn o
    let M := massTotal G.mass
    2*(1/(2*G.radius)^2) ≤ M/(M-G.mass i)^(1+2/p) := by
  let G := F.radialUnitSource hn o
  let M := massTotal G.mass
  let T := M-G.mass i
  let D := 2*G.radius
  have hM : 0 < M := massTotal_pos (by omega) G.mass_pos
  have hT : 0 < T := sub_pos.mpr (massTotal_gt_mass hn G.mass_pos i)
  have hD : 0 < D := mul_pos zero_lt_two G.radius_pos
  have hJ := F.radialUnitSource_minimum_Jensen hn hp o i
  change T*(2*T/M)^(p/2) ≤ D^p at hJ
  have hBase : 0 < 2*T/M := by positivity
  have hPower := Real.rpow_le_rpow (mul_pos hT (Real.rpow_pos_of_pos hBase _)).le hJ
    (div_pos zero_lt_two hp).le
  rw [Real.mul_rpow hT.le (Real.rpow_pos_of_pos hBase _).le,
    ← Real.rpow_mul hBase.le,show (p/2)*(2/p) = (1:ℝ) by field_simp [hp.ne'],
    Real.rpow_one,← Real.rpow_mul hD.le,show p*(2/p) = (2:ℝ) by field_simp [hp.ne'],
    Real.rpow_two] at hPower
  have hFactor : T^(2/p)*(2*T/M) = 2*T^(1+2/p)/M := by
    rw [Real.rpow_add hT,Real.rpow_one]
    ring
  rw [hFactor] at hPower
  have hWeightedBound := (div_le_iff₀ hM).mp hPower
  change 2*(1/D^2) ≤ M/T^(1+2/p)
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hT _)).mpr
  have hId : 2*(1/D^2)*T^(1+2/p) = (2*T^(1+2/p))/D^2 := by ring
  rw [hId]
  apply (div_le_iff₀ (sq_pos_of_pos hD)).mpr
  nlinarith only [hWeightedBound]

end ACS12.Configuration

end HighDirectRowRadius

section HighIncidentChordBound

namespace ACS12.HighCurrent

theorem incident_inverse_chord_bound {p q m d : ℝ} (hp : 0 < p)
    (hq : 0 < q) (hd : 0 < d) (hqm : q ≤ m) (hRow : m / d ^ p ≤ 1 / 2) :
    1 / d ≤ (2 * q) ^ (-(1 / p)) := by
  have hDp : 0 < d ^ p := Real.rpow_pos_of_pos hd p
  have hWeightedBound := (div_le_iff₀ hDp).mp hRow
  have hBase : 2 * q ≤ d ^ p := by linarith only [hqm,hWeightedBound]
  have hPow := Real.rpow_le_rpow (mul_pos (by norm_num : (0 : ℝ) < 2) hq).le hBase
    (one_div_pos.mpr hp).le
  rw [← Real.rpow_mul hd.le,mul_one_div_cancel hp.ne',Real.rpow_one] at hPow
  have hInv := one_div_le_one_div_of_le
    (Real.rpow_pos_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hq) (1 / p)) hPow
  simpa only [Real.rpow_neg (mul_pos (by norm_num : (0 : ℝ) < 2) hq).le,one_div] using hInv

end ACS12.HighCurrent

namespace ACS12.Configuration

open HighCurrent
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {p : ℝ} (F : ACS12.Configuration n p)

end ACS12.Configuration

end HighIncidentChordBound

section HighIncidentSides

namespace ACS12.Configuration

open Finset HighCurrent
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {p : ℝ} (F : ACS12.Configuration n p)

noncomputable def currentRowMark (o j : Fin n) : ℝ :=
  F.currentMasses j / F.currentChord o j ^ p

def currentIncidentSide (incoming : Bool) (o j : Fin n) : Prop :=
  if incoming then Real.pi / 2 < halfArc F.currentAngles o j
    else halfArc F.currentAngles o j < Real.pi / 2

noncomputable instance currentIncidentSide_decidable (incoming : Bool) (o j : Fin n) :
    Decidable (F.currentIncidentSide incoming o j) := by
  unfold currentIncidentSide
  cases incoming <;> dsimp <;> infer_instance

noncomputable def currentIncidentEdge (incoming : Bool) (o j : Fin n) : ℝ :=
  if incoming then F.currentEdges j o else F.currentEdges o j

noncomputable def incidentSideRow (incoming : Bool) (o : Fin n) : ℝ :=
  ∑ j ∈ univ.erase o, if F.currentIncidentSide incoming o j then F.currentRowMark o j else 0

theorem currentRowMark_nonneg (o j : Fin n) : 0 ≤ F.currentRowMark o j := by
  unfold currentRowMark
  exact div_nonneg (F.mass_pos (F.currentOrder j)).le
    (Real.rpow_nonneg (norm_nonneg _) _)

theorem currentRowMark_total (o : Fin n) :
    (∑ j ∈ univ.erase o, F.currentRowMark o j) = 2 * F.coefficient * F.radius ^ 2 := by
  have h := F.currentReweighted_radial o
  rw [sum_congr rfl (fun j hj => F.currentReweighted_row_identity (mem_erase.mp hj).1)] at h
  exact h

theorem incidentSideRows_le_radial (o : Fin n) :
    F.incidentSideRow false o + F.incidentSideRow true o ≤ 2 * F.coefficient * F.radius ^ 2 := by
  rw [← F.currentRowMark_total o]
  unfold incidentSideRow
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  have hMark := F.currentRowMark_nonneg o j
  unfold currentIncidentSide
  simp only [Bool.false_eq_true,if_false,if_true]
  split_ifs <;> simp_all; linarith

theorem currentIncidentEdge_diagonal (incoming : Bool) (o : Fin n) :
    F.currentIncidentEdge incoming o o = 0 := by
  unfold currentIncidentEdge
  split_ifs <;> exact F.currentEdges_diagonal o

theorem currentIncidentEdge_zero (incoming : Bool) {o j : Fin n} (hjo : j ≠ o)
    (hSide : ¬F.currentIncidentSide incoming o j) : F.currentIncidentEdge incoming o j = 0 := by
  cases incoming
  · change ¬halfArc F.currentAngles o j < Real.pi / 2 at hSide
    change F.currentEdges o j = 0
    unfold currentEdges shorterCurrent
    rw [if_neg (Ne.symm hjo),if_neg hSide]
  · change ¬Real.pi / 2 < halfArc F.currentAngles o j at hSide
    change F.currentEdges j o = 0
    unfold currentEdges shorterCurrent
    rw [if_neg hjo,halfArc_flip F.currentAngles hjo.symm,
      if_neg (by linarith only [le_of_not_gt hSide])]

theorem currentIncidentEdge_pair_bound (incoming : Bool) {o j : Fin n} (hjo : j ≠ o) :
    F.currentIncidentEdge incoming o j ≤
      F.currentMasses o * F.currentRowMark o j * F.currentZeta o j := by
  have hPair := F.current_pair_identity hjo.symm
  have hFirst := F.currentEdges_nonneg o j
  have hSecond := F.currentEdges_nonneg j o
  have hWeightedBound : F.currentEdges o j + F.currentEdges j o =
      F.currentMasses o * F.currentRowMark o j * F.currentZeta o j := by
    rw [hPair]
    unfold currentRowMark currentChord
    ring
  cases incoming <;> change _ ≤ F.currentMasses o * F.currentRowMark o j * F.currentZeta o j
  · change F.currentEdges o j ≤ _
    linarith only [hWeightedBound,hSecond]
  · change F.currentEdges j o ≤ _
    linarith only [hWeightedBound,hFirst]

theorem incidentSide_current_conservation (o : Fin n) :
    (∑ j, F.currentIncidentEdge false o j) = ∑ j, F.currentIncidentEdge true o j := by
  have h := F.currentEdges_divergence_zero o
  unfold nodeDivergence at h
  change (∑ j, F.currentEdges o j) = ∑ j, F.currentEdges j o
  linarith only [h]

end ACS12.Configuration

end HighIncidentSides

section HighPhysicalRectangle

namespace ACS12.Configuration

open Finset HighCurrent
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {p : ℝ} (F : ACS12.Configuration n p)

noncomputable def nonincidentCurrent (o : Fin n) : ℝ :=
  ∑ i ∈ univ.erase o, ∑ j ∈ univ.erase o,
    F.currentEdges i j * cutIndicator (F.currentAngles i) (F.currentAngles j) (F.currentAngles o)

theorem commonCurrent_node_decomposition (o : Fin n) :
    F.commonCurrent = (∑ j, F.currentEdges o j) + F.nonincidentCurrent o := by
  rw [← F.currentAt_constant (F.currentAngles o)]
  exact cutFlux_node_decomposition F.currentAngles F.currentEdges
    F.currentAngles_strictMono.injective F.currentEdges_diagonal o

end ACS12.Configuration

end HighPhysicalRectangle

section HighMinimumIncident

namespace ACS12.HighCurrent

noncomputable def minimumIncidentBound (p q : ℝ) : ℝ :=
  (q / 2) * (2 * q) ^ (-(1 / p))

end ACS12.HighCurrent

namespace ACS12.Configuration

open Finset HighCurrent
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {p : ℝ} (F : ACS12.Configuration n p)

theorem incidentSideRow_atom_le (incoming : Bool) (o j : Fin n)
    (hj : j ∈ univ.erase o) (hSide : F.currentIncidentSide incoming o j) :
    F.currentRowMark o j ≤ F.incidentSideRow incoming o := by
  have h := single_le_sum
    (f := fun k => if F.currentIncidentSide incoming o k then F.currentRowMark o k else 0)
    (fun k _ => by split_ifs; exact F.currentRowMark_nonneg o k; exact le_rfl) hj
  rw [if_pos hSide] at h
  exact h

theorem incidentSide_current_zeta_upper (incoming : Bool) (o : Fin n) {B : ℝ}
    (hB : 0 ≤ B) (hHalf : F.incidentSideRow incoming o ≤ 1 / 2)
    (hZ : ∀ j ∈ univ.erase o, F.currentIncidentSide incoming o j → F.currentZeta o j ≤ B) :
    (∑ j, F.currentIncidentEdge incoming o j) ≤ (F.currentMasses o / 2) * B := by
  let q := F.currentMasses o
  have hq : 0 < q := F.mass_pos (F.currentOrder o)
  have hPoint (j : Fin n) (hj : j ∈ univ.erase o) :
      F.currentIncidentEdge incoming o j ≤
        (q * B) * (if F.currentIncidentSide incoming o j then F.currentRowMark o j else 0) := by
    have hjo := (mem_erase.mp hj).1
    by_cases hSide : F.currentIncidentSide incoming o j
    · rw [if_pos hSide]
      calc
        _ ≤ q * F.currentRowMark o j * F.currentZeta o j := F.currentIncidentEdge_pair_bound incoming hjo
        _ ≤ q * F.currentRowMark o j * B :=
          mul_le_mul_of_nonneg_left (hZ j hj hSide) (mul_nonneg hq.le (F.currentRowMark_nonneg o j))
        _ = _ := by ring
    · rw [F.currentIncidentEdge_zero incoming hjo hSide,if_neg hSide,mul_zero]
  have hSum := sum_le_sum hPoint
  rw [← mul_sum] at hSum
  have hAll : (∑ j, F.currentIncidentEdge incoming o j) =
      ∑ j ∈ univ.erase o, F.currentIncidentEdge incoming o j := by
    rw [sum_erase_eq_sub (mem_univ o),F.currentIncidentEdge_diagonal,sub_zero]
  rw [hAll]
  have hScaled := mul_le_mul_of_nonneg_left hHalf (mul_nonneg hq.le hB)
  change (∑ j ∈ univ.erase o, F.currentIncidentEdge incoming o j) ≤ (q / 2) * B
  change (∑ j ∈ univ.erase o, F.currentIncidentEdge incoming o j) ≤
    (q * B) * F.incidentSideRow incoming o at hSum
  linarith only [hSum,hScaled]

end ACS12.Configuration

end HighMinimumIncident

section HighIncidentBound

namespace ACS12.HighCurrent

theorem minimumIncidentBound_pos {p q : ℝ} (hq : 0 < q) :
    0 < minimumIncidentBound p q :=
  mul_pos (div_pos hq (by norm_num)) (Real.rpow_pos_of_pos (mul_pos (by norm_num) hq) _)

theorem minimumIncidentBound_eq {p q : ℝ} (hq : 0 < q) :
    minimumIncidentBound p q = (2 : ℝ) ^ (-1 - 1 / p) * q ^ (1 - 1 / p) := by
  have hTwo : (2 : ℝ) ^ (-1 - 1 / p) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / p)) := by
    rw [show -1 - 1 / p = -1 + -(1 / p) by ring,Real.rpow_add (by norm_num : (0 : ℝ) < 2),Real.rpow_neg_one]
    norm_num
  have hQ : q ^ (1 - 1 / p) = q * q ^ (-(1 / p)) := by
    rw [show 1 - 1 / p = 1 + -(1 / p) by ring,Real.rpow_add hq,Real.rpow_one]
  unfold minimumIncidentBound
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hq.le,hTwo,hQ]
  ring

theorem minimumIncidentBound_mass_mono {p q Q : ℝ} (hp : 1 ≤ p) (hq : 0 < q) (hqQ : q ≤ Q) :
    minimumIncidentBound p q ≤ minimumIncidentBound p Q := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hExponent : 0 ≤ 1 - 1 / p := by
    have h := (div_le_one hp₀).mpr hp
    linarith only [h]
  rw [minimumIncidentBound_eq hq,minimumIncidentBound_eq (hq.trans_le hqQ)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hq.le hqQ hExponent)
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).le

theorem minimumIncidentBound_exponent_le_four {p q : ℝ} (hp : 4 ≤ p)
    (hq : 0 < q) (hqHalf : q ≤ 1 / 2) :
    minimumIncidentBound p q ≤ minimumIncidentBound 4 q := by
  have hp₀ : 0 < p := by linarith only [hp]
  have hExp : -(1 / 4 : ℝ) ≤ -(1 / p) := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hp
    linarith only [h]
  have hPow := Real.rpow_le_rpow_of_exponent_ge
    (mul_pos (by norm_num : (0 : ℝ) < 2) hq) (by linarith only [hqHalf] : 2 * q ≤ 1) hExp
  exact mul_le_mul_of_nonneg_left hPow (div_nonneg hq.le (by norm_num))

theorem minimumIncidentBound_four_power {q : ℝ} (hq : 0 < q) :
    minimumIncidentBound 4 q ^ (4 : ℕ) = q ^ (3 : ℕ) / 32 := by
  have hBase : 0 < 2 * q := mul_pos (by norm_num) hq
  have hPower : ((2 * q) ^ (-(1 / 4 : ℝ))) ^ (4 : ℕ) = (2 * q)⁻¹ := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hBase.le]
    norm_num only [Nat.cast_ofNat,show (-(1 / 4 : ℝ)) * 4 = -1 by norm_num,Real.rpow_neg_one]
  unfold minimumIncidentBound
  rw [mul_pow,hPower]
  field_simp [hq.ne']
  ring

end ACS12.HighCurrent

end HighIncidentBound

section HighIncidentRadius

namespace ACS12.Configuration

open Finset HighCurrent
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {p : ℝ} (F : ACS12.Configuration n p)

theorem incidentSide_zeta_radius_bound (hp : 0 < p) (incoming : Bool) (o : Fin n)
    (hMin : ∀ j, F.currentMasses o ≤ F.currentMasses j)
    (hHalf : F.incidentSideRow incoming o ≤ 1 / 2) (j : Fin n)
    (hj : j ∈ univ.erase o) (hSide : F.currentIncidentSide incoming o j) :
    F.currentZeta o j ≤ Real.sqrt
      ((2 * F.currentMasses o) ^ (-(2 / p)) - 1 / (2 * F.radius) ^ 2) := by
  have hq : 0 < F.currentMasses o := F.mass_pos (F.currentOrder o)
  have hChord := F.currentChord_pos (mem_erase.mp hj).1
  have hAtom := (F.incidentSideRow_atom_le incoming o j hj hSide).trans hHalf
  have hInv := incident_inverse_chord_bound hp hq hChord (hMin j) hAtom
  have hSq := pow_le_pow_left₀ (one_div_pos.mpr hChord).le hInv 2
  have hId := F.currentZeta_chord_identity (Ne.symm (mem_erase.mp hj).1)
  change 1 / (2 * F.radius) ^ 2 + F.currentZeta o j ^ 2 = 1 / F.currentChord o j ^ 2 at hId
  have hInvSq : (1 / F.currentChord o j) ^ (2 : ℕ) = 1 / F.currentChord o j ^ (2 : ℕ) := by
    rw [div_pow,one_pow]
  have hPower : ((2 * F.currentMasses o) ^ (-(1 / p))) ^ (2 : ℕ) =
      (2 * F.currentMasses o) ^ (-(2 / p)) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (mul_pos (by norm_num : (0 : ℝ) < 2) hq).le]
    congr 1
    push_cast
    ring
  rw [hPower,hInvSq] at hSq
  exact Real.le_sqrt_of_sq_le (by linarith only [hSq,hId])

theorem incidentSide_current_radius_upper (hp : 0 < p) (incoming : Bool) (o : Fin n)
    (hMin : ∀ j, F.currentMasses o ≤ F.currentMasses j)
    (hHalf : F.incidentSideRow incoming o ≤ 1 / 2) :
    (∑ j, F.currentIncidentEdge incoming o j) ≤ (F.currentMasses o / 2) *
      Real.sqrt ((2 * F.currentMasses o) ^ (-(2 / p)) - 1 / (2 * F.radius) ^ 2) := by
  apply F.incidentSide_current_zeta_upper incoming o (Real.sqrt_nonneg _) hHalf
  intro j hj hSide
  exact F.incidentSide_zeta_radius_bound hp incoming o hMin hHalf j hj hSide

theorem minimum_incident_radius_upper (hp : 0 < p) (o : Fin n)
    (hMin : ∀ j, F.currentMasses o ≤ F.currentMasses j)
    (hRow : 2 * F.coefficient * F.radius ^ 2 = 1) :
    (∑ j, F.currentEdges o j) ≤ (F.currentMasses o / 2) *
      Real.sqrt ((2 * F.currentMasses o) ^ (-(2 / p)) - 1 / (2 * F.radius) ^ 2) := by
  have hSides := F.incidentSideRows_le_radial o
  rw [hRow] at hSides
  have hOne : F.incidentSideRow false o ≤ 1 / 2 ∨ F.incidentSideRow true o ≤ 1 / 2 := by
    by_cases h : F.incidentSideRow false o ≤ 1 / 2
    · exact Or.inl h
    · right
      linarith only [hSides,lt_of_not_ge h]
  change (∑ j, F.currentIncidentEdge false o j) ≤ _
  rcases hOne with h | h
  · exact F.incidentSide_current_radius_upper hp false o hMin h
  · rw [F.incidentSide_current_conservation o]
    exact F.incidentSide_current_radius_upper hp true o hMin h

end ACS12.Configuration

end HighIncidentRadius

section QuarticAdjacentRadius

namespace ACS12.Configuration

open Finset

/-- Keep both nearest ranks in the regular comparison to the normalized
physical row. Each has mass-root weight at least the minimum mass. -/
theorem quartic_adjacent_radius {n : ℕ} [NeZero n] {p : ℝ} (F : Configuration n p)
    (hn : 5 ≤ n) (hp : 0 < p) {q : ℝ} (hq : 0 < q) (hMin : ∀ j, q ≤ F.mass j)
    (hLevel : 2 * F.coefficient * F.radius ^ 2 = 1) :
    (1 / (2 * F.radius) ^ 2) * (2 * q) ^ (2 / p) ≤ Real.sin (Real.pi / (n : ℝ)) ^ 2 := by
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN₁ : (1 : ℝ) < (n : ℝ) := Nat.one_lt_cast.mpr (by omega)
  have hp₁ : 0 < p + 1 := by linarith
  have hR : 0 < 2 * F.radius := mul_pos zero_lt_two F.radius_pos
  let D := 2 * F.radius * Real.sin (Real.pi / (n : ℝ))
  have hD : 0 < D := by
    unfold D
    apply mul_pos hR
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity)
      ((div_lt_iff₀ hN).mpr (by nlinarith only [mul_pos Real.pi_pos (sub_pos.mpr hN₁)]))
  have hFirst : ((1 : Fin n) : ℕ) = 1 :=
    (Fin.val_one' n).trans (Nat.mod_eq_of_lt (by omega))
  have hLast : ((-1 : Fin n) : ℕ) = n - 1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp
  have hFirst0 : (1 : Fin n) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_zero] at hv
    omega
  have hLast0 : (-1 : Fin n) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_zero] at hv
    omega
  have hDistinct : (1 : Fin n) ≠ -1 := by
    intro h
    have hv := congrArg Fin.val h
    omega
  have hFirstReal : ((1 : Fin n) : ℝ) = 1 := by exact_mod_cast hFirst
  have hLastReal : ((-1 : Fin n) : ℝ) = (n : ℝ) - 1 := by
    change (((-1 : Fin n) : ℕ) : ℝ) = (n : ℝ) - 1
    rw [hLast, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  let A (k : Fin n) := Rank.meanRoot p F.mass ^ (p + 1) /
    (2 * F.radius * Real.sin (Real.pi * (k : ℝ) / (n : ℝ))) ^ p
  have hAFirst : A 1 = Rank.meanRoot p F.mass ^ (p + 1) / D ^ p := by
    simp only [A, D, hFirstReal, mul_one]
  have hALast : A (-1) = Rank.meanRoot p F.mass ^ (p + 1) / D ^ p := by
    unfold A D
    rw [hLastReal, show Real.pi * ((n : ℝ) - 1) / (n : ℝ) = Real.pi - Real.pi / (n : ℝ) by
      field_simp [hN.ne'], Real.sin_pi_sub]
  have hRoot : q ^ (1 / (p + 1)) ≤ Rank.meanRoot p F.mass := by
    unfold Rank.meanRoot
    apply (le_div_iff₀ hN).mpr
    calc
      q ^ (1 / (p + 1)) * (n : ℝ) = ∑ _ : Fin n, q ^ (1 / (p + 1)) := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum fun i _ => Real.rpow_le_rpow hq.le (hMin i) (by positivity)
  have hWeight : q ≤ Rank.meanRoot p F.mass ^ (p + 1) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hq.le _) hRoot hp₁.le
    rwa [← Real.rpow_mul hq.le, one_div_mul_cancel hp₁.ne', Real.rpow_one] at h
  have hNonneg (k : Fin n) : 0 ≤ A k := by
    have ht0 : 0 ≤ Real.pi * (k : ℝ) / (n : ℝ) := by positivity
    have htπ : Real.pi * (k : ℝ) / (n : ℝ) ≤ Real.pi := by
      apply (div_le_iff₀ hN).mpr
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr k.isLt.le) Real.pi_pos.le
    exact div_nonneg
      (Real.rpow_nonneg ((Real.rpow_nonneg hq.le _).trans hRoot) _)
      (Real.rpow_nonneg (mul_nonneg hR.le (Real.sin_nonneg_of_nonneg_of_le_pi ht0 htπ)) _)
  have hSub : ({1, -1} : Finset (Fin n)) ⊆ univ.erase 0 := by
    intro k hk
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact mem_erase.mpr ⟨hFirst0, mem_univ _⟩
    · exact mem_erase.mpr ⟨hLast0, mem_univ _⟩
  have hPair := sum_le_sum_of_subset_of_nonneg (f := A) hSub fun k _ _ => hNonneg k
  rw [sum_pair hDistinct, hAFirst, hALast] at hPair
  have hRow := Rank.referenceRow_le hp.le F
  rw [hLevel] at hRow
  change (∑ k ∈ (univ : Finset (Fin n)).erase 0, A k) ≤ 1 at hRow
  have hDP : 0 < D ^ p := Real.rpow_pos_of_pos hD _
  have hTerm := div_le_div_of_nonneg_right hWeight hDP.le
  have hUpper : (2 * q) / D ^ p ≤ 1 := by
    rw [two_mul, add_div]
    exact (add_le_add hTerm hTerm).trans (hPair.trans hRow)
  have hPower : 2 * q ≤ D ^ p := by
    simpa using (div_le_iff₀ hDP).mp hUpper
  have hSquare := Real.rpow_le_rpow (show 0 ≤ 2 * q by positivity) hPower
    (show 0 ≤ 2 / p by positivity)
  rw [← Real.rpow_mul hD.le, show p * (2 / p) = 2 by field_simp [hp.ne'], Real.rpow_two] at hSquare
  rw [one_div_mul_eq_div, div_le_iff₀ (sq_pos_of_pos hR)]
  simpa only [D, mul_pow, mul_comm] using hSquare

/-- The exact five-label cap follows from monotonicity of the nearest sine. -/
theorem quartic_adjacent_radius_five {n : ℕ} [NeZero n] {p : ℝ} (F : Configuration n p)
    (hn : 5 ≤ n) (hp : 0 < p) {q : ℝ} (hq : 0 < q) (hMin : ∀ j, q ≤ F.mass j)
    (hLevel : 2 * F.coefficient * F.radius ^ 2 = 1) :
    (1 / (2 * F.radius) ^ 2) * (2 * q) ^ (2 / p) ≤ (5 - Real.sqrt 5) / 8 := by
  have hN : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ht0 : 0 ≤ Real.pi / (n : ℝ) := by positivity
  have ht5 : Real.pi / (n : ℝ) ≤ Real.pi / 5 := by gcongr
  have hs := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(Real.pi / 2) ≤ Real.pi / (n : ℝ) by linarith [Real.pi_pos])
    (show Real.pi / 5 ≤ Real.pi / 2 by linarith [Real.pi_pos]) ht5
  rw [← five_sin_sq]
  exact (F.quartic_adjacent_radius hn hp hq hMin hLevel).trans
    (pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith [Real.pi_pos])) hs 2)

end ACS12.Configuration

end QuarticAdjacentRadius

section QuarticCrossPrimitive

namespace ACS12.HighCurrent

open Finset MeasureTheory

private theorem arc_antitone_integral {ι : Type*} [DecidableEq ι]
    (t w : ι → ℝ) (S : Finset ι) {a b : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hCont : ContinuousOn f (Set.Icc a b))
    (hPos : ∀ x ∈ Set.Icc a b, 0 ≤ f x) (hAnti : AntitoneOn f (Set.Icc a b))
    (hDom : ∀ i ∈ S, t i ∈ Set.Icc a b)
    (hFirst : ∀ i ∈ S, w i ≤ t i - a)
    (hSep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → w i ≤ |t i - t j|) :
    (∑ i ∈ S, w i * f (t i)) ≤ ∫ x in a..b, f x := by
  suffices hAll : ∀ T : Finset ι, T ⊆ S → ∀ c ∈ Set.Icc a b,
      (∀ i ∈ T, c ≤ t i ∧ w i ≤ t i - c) →
      (∑ i ∈ T, w i * f (t i)) ≤ ∫ x in c..b, f x by
    exact hAll S Subset.rfl a ⟨le_rfl, hab⟩ (fun i hi => ⟨(hDom i hi).1, hFirst i hi⟩)
  intro T
  induction T using Finset.strongInductionOn
  rename_i T ih
  intro hTS c hc hDomC
  by_cases hT : T.Nonempty
  · obtain ⟨i, hi, hiMin⟩ := T.exists_min_image t hT
    have hti := hDom i (hTS hi)
    have hct := (hDomC i hi).1
    have hInt₁ : IntervalIntegrable f volume c (t i) :=
      (hCont.mono (by rw [Set.uIcc_of_le hct]; exact Set.Icc_subset_Icc hc.1 hti.2)).intervalIntegrable
    have hInt₂ : IntervalIntegrable f volume (t i) b :=
      (hCont.mono (by rw [Set.uIcc_of_le hti.2]; exact Set.Icc_subset_Icc_left hti.1)).intervalIntegrable
    have hTermBound : w i * f (t i) ≤ ∫ x in c..t i, f x := by
      have hLower := intervalIntegral.integral_mono_on hct (intervalIntegrable_const (c := f (t i)))
        hInt₁ (fun x hx => hAnti ⟨hc.1.trans hx.1, hx.2.trans hti.2⟩ hti hx.2)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hLower
      exact (mul_le_mul_of_nonneg_right (hDomC i hi).2 (hPos _ hti)).trans hLower
    have hLater := ih (T.erase i) (erase_ssubset hi) (fun j hj => hTS (mem_of_mem_erase hj)) (t i) hti
      (fun j hj => by
        have hjT := mem_of_mem_erase hj
        have hOrd := hiMin j hjT
        have hGap := hSep j (hTS hjT) i (hTS hi) (mem_erase.mp hj).1
        exact ⟨hOrd, by rwa [abs_of_nonneg (sub_nonneg.mpr hOrd)] at hGap⟩)
    rw [← sum_erase_add T (fun j => w j * f (t j)) hi,
      ← intervalIntegral.integral_add_adjacent_intervals hInt₁ hInt₂]
    linarith only [hTermBound, hLater]
  · rw [not_nonempty_iff_eq_empty.mp hT, sum_empty]
    exact intervalIntegral.integral_nonneg hc.2 (fun x hx => hPos x ⟨hc.1.trans hx.1, hx.2⟩)

noncomputable def crossSlice (K : ℝ → ℝ) (t v : ℝ) : ℝ :=
  K (t + max t v) - K (2 * max t v) / 2

private theorem crossSlice_add (K : ℝ → ℝ) (t v : ℝ) :
    crossSlice K t v + crossSlice K v t = K (t + v) := by
  rcases le_total t v with h | h
  · simp only [crossSlice, max_eq_right h, max_eq_left h, show v + v = 2 * v by ring]
    ring
  · simp only [crossSlice, max_eq_left h, max_eq_right h, show t + t = 2 * t by ring, add_comm v t]
    ring

theorem crossSlice_nonneg {K : ℝ → ℝ} (hNon : ∀ s > 0, 0 ≤ K s)
    (hAnti : AntitoneOn K (Set.Ioi 0)) {t v : ℝ} (ht : 0 < t) :
    0 ≤ crossSlice K t v := by
  have hOrd : t + max t v ≤ 2 * max t v := by linarith only [le_max_left t v]
  have h₁ : 0 < t + max t v := by linarith only [ht, le_max_left t v]
  have h₂ : 0 < 2 * max t v := h₁.trans_le hOrd
  have h := hAnti (Set.mem_Ioi.mpr h₁) (Set.mem_Ioi.mpr h₂) hOrd
  unfold crossSlice
  linarith only [h, hNon _ h₂]

private theorem crossSlice_antitone {K : ℝ → ℝ} (hK : ConvexOn ℝ (Set.Ioi 0) K)
    {t : ℝ} (ht : 0 < t) : Antitone (crossSlice K t) := by
  intro u v huv
  let a := max t u
  let b := max t v
  have ha : t ≤ a := le_max_left _ _
  have hab : a ≤ b := max_le_max_left _ huv
  rcases hab.eq_or_lt with hab | hab
  · change K (t + b) - K (2 * b) / 2 ≤ K (t + a) - K (2 * a) / 2
    rw [hab]
  have hA : 0 < t + a := by linarith only [ht, ha]
  have hB : 0 < t + b := by linarith only [hA, hab]
  have hC : 0 < 2 * a := by linarith only [ht, ha]
  have hD : 0 < 2 * b := by linarith only [hC, hab]
  have h₁ := hK.secant_mono (Set.mem_Ioi.mpr hA) (Set.mem_Ioi.mpr hB) (Set.mem_Ioi.mpr hD)
    (by linarith only [hab] : t + b ≠ t + a)
    (by linarith only [ha, hab] : 2 * b ≠ t + a)
    (by linarith only [ha, hab] : t + b ≤ 2 * b)
  have h₂ := hK.secant_mono (Set.mem_Ioi.mpr hD) (Set.mem_Ioi.mpr hA) (Set.mem_Ioi.mpr hC)
    (by linarith only [ha, hab] : t + a ≠ 2 * b)
    (by linarith only [hab] : 2 * a ≠ 2 * b)
    (by linarith only [ha] : t + a ≤ 2 * a)
  have h₂' : (K (2 * b) - K (t + a)) / (2 * b - (t + a)) ≤
      (K (2 * b) - K (2 * a)) / (2 * b - 2 * a) := by
    rw [← neg_sub (K (t + a)) (K (2 * b)), ← neg_sub (t + a) (2 * b), neg_div_neg_eq,
      ← neg_sub (K (2 * a)) (K (2 * b)), ← neg_sub (2 * a) (2 * b), neg_div_neg_eq]
    exact h₂
  have hSlope : (K (t + b) - K (t + a)) / (b - a) ≤
      ((K (2 * b) - K (2 * a)) / 2) / (b - a) := by
    have h := h₁.trans h₂'
    rw [show t + b - (t + a) = b - a by ring, show 2 * b - 2 * a = 2 * (b - a) by ring] at h
    convert h using 1
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
    ring
  have h := (div_le_div_iff_of_pos_right (sub_pos.mpr hab)).mp hSlope
  change K (t + b) - K (2 * b) / 2 ≤ K (t + a) - K (2 * a) / 2
  linarith only [h]

/-- Split a crossing symmetrically. On each side the mass of an atom is bounded
by the length of the preceding gap, so a single integral suffices. -/
theorem quartic_crossing_primitive {ι : Type*} [DecidableEq ι] (A B : Finset ι)
    (t s m : ι → ℝ) {L : ℝ} (hL : 0 ≤ L) {K : ℝ → ℝ}
    (hK : ConvexOn ℝ (Set.Ioi 0) K) (hCont : ContinuousOn K (Set.Ioi 0))
    (hNon : ∀ z > 0, 0 ≤ K z) (hAnti : AntitoneOn K (Set.Ioi 0))
    (hm : ∀ i ∈ A ∪ B, 0 < m i)
    (ht : ∀ i ∈ A, t i ∈ Set.Icc 0 L) (hs : ∀ j ∈ B, s j ∈ Set.Icc 0 L)
    (hAt : ∀ i ∈ A, m i ≤ t i) (hBs : ∀ j ∈ B, m j ≤ s j)
    (hPackA : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → m i ≤ |t i - t j|)
    (hPackB : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → m i ≤ |s i - s j|) :
    (∑ i ∈ A, ∑ j ∈ B, m i * m j * K (t i + s j)) ≤
      (∑ i ∈ A, m i * ∫ v in (0 : ℝ)..L, crossSlice K (t i) v) +
      (∑ j ∈ B, m j * ∫ v in (0 : ℝ)..L, crossSlice K (s j) v) := by
  have hTermBound (T : Finset ι) (x : ι → ℝ)
      (hx : ∀ i ∈ T, x i ∈ Set.Icc 0 L) (hFirst : ∀ i ∈ T, m i ≤ x i)
      (hPack : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → m i ≤ |x i - x j|)
      {z : ℝ} (hz : 0 < z) :
      (∑ i ∈ T, m i * crossSlice K z (x i)) ≤ ∫ v in (0 : ℝ)..L, crossSlice K z v := by
    apply arc_antitone_integral x m T hL
    · unfold crossSlice
      apply ContinuousOn.sub
      · exact hCont.comp (by fun_prop) (fun v _ => by
          change 0 < z + max z v
          linarith only [hz, le_max_left z v])
      · apply ContinuousOn.div_const
        exact hCont.comp (by fun_prop) (fun v _ => by
          change 0 < 2 * max z v
          linarith only [hz, le_max_left z v])
    · exact fun _ _ => crossSlice_nonneg hNon hAnti hz
    · exact (crossSlice_antitone hK hz).antitoneOn _
    · exact hx
    · simpa only [sub_zero] using hFirst
    · exact hPack
  have hA (i : ι) (hi : i ∈ A) : 0 < t i := (hm i (mem_union_left _ hi)).trans_le (hAt i hi)
  have hB (j : ι) (hj : j ∈ B) : 0 < s j := (hm j (mem_union_right _ hj)).trans_le (hBs j hj)
  have h₁ := sum_le_sum (s := A) (fun i hi =>
    mul_le_mul_of_nonneg_left (hTermBound B s hs hBs hPackB (hA i hi))
      (hm i (mem_union_left _ hi)).le)
  have h₂ := sum_le_sum (s := B) (fun j hj =>
    mul_le_mul_of_nonneg_left (hTermBound A t ht hAt hPackA (hB j hj))
      (hm j (mem_union_right _ hj)).le)
  calc
    _ = (∑ i ∈ A, m i * ∑ j ∈ B, m j * crossSlice K (t i) (s j)) +
        (∑ j ∈ B, m j * ∑ i ∈ A, m i * crossSlice K (s j) (t i)) := by
      simp only [mul_sum]
      rw [sum_comm (s := B), ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      rw [← crossSlice_add K (t i) (s j)]
      ring
    _ ≤ _ := add_le_add h₁ h₂

/-- The whole truncated kernel is integrated exactly, including the endpoint of support. -/
theorem crossSlice_integral {K : ℝ → ℝ} {t L : ℝ}
    (ht : 0 < t) (htL : t ≤ L)
    (hCont : ContinuousOn K (Set.Ioi 0)) (hZero : ∀ x, L ≤ x → K x = 0) :
    (∫ v in (0 : ℝ)..L, crossSlice K t v) =
      t / 2 * K (2 * t) + (3 / 4) * ∫ v in (2 * t)..(2 * L), K v := by
  have hC : Continuous fun v => crossSlice K t v := by
    apply continuous_iff_continuousAt.mpr
    intro v
    unfold crossSlice
    apply ContinuousAt.sub
    · exact (hCont.continuousAt (Ioi_mem_nhds (by linarith only [ht, le_max_left t v]))).comp
        (by fun_prop)
    · apply ContinuousAt.div_const
      exact (hCont.continuousAt (Ioi_mem_nhds (by linarith only [ht, le_max_left t v]))).comp
        (by fun_prop)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hC.intervalIntegrable (μ := volume) 0 t) (hC.intervalIntegrable (μ := volume) t L)]
  have hStart : (∫ v in (0 : ℝ)..t, crossSlice K t v) = t / 2 * K (2 * t) := by
    calc
      _ = ∫ _v in (0 : ℝ)..t, K (2 * t) / 2 := by
        apply intervalIntegral.integral_congr
        intro v hv
        rw [Set.uIcc_of_le ht.le] at hv
        unfold crossSlice
        rw [max_eq_left hv.2, show t + t = 2 * t by ring]
        ring
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
  let f (v : ℝ) := K (t + v)
  let g (v : ℝ) := K (2 * v) / 2
  have hf : IntervalIntegrable f volume t L := by
    apply ContinuousOn.intervalIntegrable
    apply hCont.comp (by fun_prop)
    intro v hv
    rw [Set.uIcc_of_le htL] at hv
    change 0 < t + v
    linarith only [ht, hv.1]
  have hg : IntervalIntegrable g volume t L := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div_const
    apply hCont.comp (by fun_prop)
    intro v hv
    rw [Set.uIcc_of_le htL] at hv
    change 0 < 2 * v
    linarith only [ht, hv.1]
  have hEnd : (∫ v in t..L, crossSlice K t v) = (3 / 4) * ∫ v in (2 * t)..(2 * L), K v := by
    have hFn : (∫ v in t..L, crossSlice K t v) = ∫ v in t..L, f v - g v := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [Set.uIcc_of_le htL] at hv
      simp only [crossSlice, max_eq_right hv.1, f, g]
    rw [hFn, intervalIntegral.integral_sub hf hg]
    dsimp only [f, g]
    rw [intervalIntegral.integral_comp_add_left, intervalIntegral.integral_div,
      intervalIntegral.integral_comp_mul_left K (by norm_num : (2 : ℝ) ≠ 0), smul_eq_mul,
      show t + t = 2 * t by ring]
    have hEq : (∫ v in (2 * t)..(t + L), K v) = ∫ v in (2 * t)..(2 * L), K v := by
      have hI {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : IntervalIntegrable K volume a b :=
        (hCont.mono (by rw [Set.uIcc_of_le hab]; exact fun _ hx => ha.trans_le hx.1)).intervalIntegrable
      have hZ : (∫ v in (t + L)..(2 * L), K v) = 0 := by
        rw [← intervalIntegral.integral_zero]
        apply intervalIntegral.integral_congr
        intro v hv
        rw [Set.uIcc_of_le (show t + L ≤ 2 * L by linarith only [htL])] at hv
        exact hZero v (by linarith only [ht, hv.1])
      have hAdd := intervalIntegral.integral_add_adjacent_intervals
        (hI (by positivity : 0 < 2 * t) (by linarith only [htL] : 2 * t ≤ t + L))
        (hI (by linarith only [ht, htL] : 0 < t + L) (by linarith only [htL] : t + L ≤ 2 * L))
      exact (by simpa only [hZ, add_zero] using hAdd)
    rw [hEq]
    ring
  rw [hStart, hEnd]

end ACS12.HighCurrent

end QuarticCrossPrimitive

section QuarticArcKernel

namespace ACS12.HighCurrent

open Set Filter MeasureTheory
open scoped Topology

private noncomputable def arcKernelInterior (p t : ℝ) : ℝ :=
  Real.cos t * Real.sin t ^ (-(p + 1))

noncomputable def quarticArcKernel (p t : ℝ) : ℝ :=
  if t ≤ Real.pi / 2 then arcKernelInterior p t else 0

private noncomputable def arcKernelFirst (p t : ℝ) : ℝ :=
  -(Real.sin t ^ (-(p + 2))) * (p + 1 - p * Real.sin t ^ 2)

private theorem arcKernelInterior_deriv (p : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 Real.pi) :
    HasDerivAt (arcKernelInterior p) (arcKernelFirst p t) t := by
  have hs := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hPow := (Real.hasDerivAt_sin t).rpow_const (p := -(p + 1))
    (Or.inl hs.ne')
  have h := (Real.hasDerivAt_cos t).mul hPow
  refine h.congr_deriv ?_
  simp only [arcKernelFirst, show -(p + 1) - 1 = -(p + 2) by ring]
  rw [show -(p + 1) = -(p + 2) + 1 by ring, Real.rpow_add hs, Real.rpow_one]
  linear_combination (-((p + 1) * Real.sin t ^ (-(p + 2)))) * Real.sin_sq_add_cos_sq t

private theorem arcKernelFirst_deriv (p : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 Real.pi) :
    HasDerivAt (arcKernelFirst p)
      (Real.cos t * Real.sin t ^ (-(p + 3)) *
        ((p + 1) * (p + 2) - p ^ 2 * Real.sin t ^ 2)) t := by
  have hs := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hSin := Real.hasDerivAt_sin t
  have hPow := (hSin.rpow_const (p := -(p + 2)) (Or.inl hs.ne')).neg
  have hB := ((hSin.pow 2).const_mul p).const_sub (p + 1)
  refine (hPow.mul hB).congr_deriv ?_
  simp only [Pi.neg_apply, Pi.pow_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat,
    show -(p + 2) - 1 = -(p + 3) by ring]
  rw [show -(p + 2) = -(p + 3) + 1 by ring, Real.rpow_add hs, Real.rpow_one]
  ring

private theorem arcKernelInterior_convex {p a : ℝ} (hp : 0 ≤ p) (ha : 0 < a) :
    ConvexOn ℝ (Icc a (Real.pi / 2)) (arcKernelInterior p) := by
  have hMem (t : ℝ) (ht : t ∈ Icc a (Real.pi / 2)) : t ∈ Ioo 0 Real.pi :=
    ⟨ha.trans_le ht.1, ht.2.trans_lt (by linarith only [Real.pi_pos])⟩
  apply convexOn_of_deriv2_nonneg (convex_Icc _ _)
  · exact fun t ht => (arcKernelInterior_deriv p (hMem t ht)).continuousAt.continuousWithinAt
  · exact fun t ht => (arcKernelInterior_deriv p (hMem t (interior_subset ht))).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht' := hMem t (interior_subset ht)
    have hEq : deriv (arcKernelInterior p) =ᶠ[𝓝 t] arcKernelFirst p := by
      filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with u hu
      exact (arcKernelInterior_deriv p hu).deriv
    exact ((arcKernelFirst_deriv p ht').congr_of_eventuallyEq hEq).differentiableAt.differentiableWithinAt
  · intro t ht
    have hCap := interior_subset ht
    have ht' := hMem t hCap
    have hEq : deriv (arcKernelInterior p) =ᶠ[𝓝 t] arcKernelFirst p := by
      filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with u hu
      exact (arcKernelInterior_deriv p hu).deriv
    have hcos : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith only [Real.pi_pos, ht'.1], hCap.2⟩
    have hB : 0 ≤ (p + 1) * (p + 2) - p ^ 2 * Real.sin t ^ 2 := by
      nlinarith only [hp, mul_nonneg (sq_nonneg p) (sq_nonneg (Real.cos t)),
        congrArg (p ^ 2 * ·) (Real.sin_sq_add_cos_sq t)]
    rw [Function.iterate_succ_apply', Function.iterate_one, hEq.deriv_eq, (arcKernelFirst_deriv p ht').deriv]
    exact mul_nonneg (mul_nonneg hcos (Real.rpow_nonneg (Real.sin_pos_of_pos_of_lt_pi ht'.1 ht'.2).le _)) hB

theorem quarticArcKernel_zero (p : ℝ) {t : ℝ} (ht : Real.pi / 2 ≤ t) :
    quarticArcKernel p t = 0 := by
  rcases ht.eq_or_lt with rfl | h
  · simp [quarticArcKernel, arcKernelInterior, Real.sin_pi_div_two, Real.cos_pi_div_two]
  · exact if_neg (not_le_of_gt h)

theorem quarticArcKernel_nonneg (p : ℝ) {t : ℝ} (ht : 0 < t) : 0 ≤ quarticArcKernel p t := by
  unfold quarticArcKernel
  split_ifs with h
  · exact mul_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith only [Real.pi_pos, ht], h⟩)
      (Real.rpow_nonneg (Real.sin_pos_of_pos_of_lt_pi ht (by linarith only [Real.pi_pos, h])).le _)
  · exact le_rfl

theorem quarticArcKernel_antitone {p : ℝ} (hp : 0 ≤ p) :
    AntitoneOn (quarticArcKernel p) (Ioi 0) := by
  intro a ha b hb hab
  by_cases hB : b ≤ Real.pi / 2
  · have hA := hab.trans hB
    simp only [quarticArcKernel, if_pos hA, if_pos hB]
    suffices h : AntitoneOn (arcKernelInterior p) (Icc a (Real.pi / 2)) from
      h ⟨le_rfl, hA⟩ ⟨hab, hB⟩ hab
    have hMem (t : ℝ) (ht : t ∈ Icc a (Real.pi / 2)) : t ∈ Ioo 0 Real.pi :=
      ⟨ha.trans_le ht.1, ht.2.trans_lt (by linarith only [Real.pi_pos])⟩
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun t ht => (arcKernelInterior_deriv p (hMem t ht)).continuousAt.continuousWithinAt
    · exact fun t ht => (arcKernelInterior_deriv p (hMem t (interior_subset ht))).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := hMem t (interior_subset ht)
      rw [(arcKernelInterior_deriv p ht').deriv]
      have hB : 0 ≤ p + 1 - p * Real.sin t ^ 2 := by
        nlinarith only [hp, mul_nonneg hp (sq_nonneg (Real.cos t)),
          congrArg (p * ·) (Real.sin_sq_add_cos_sq t)]
      exact mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (Real.rpow_nonneg (Real.sin_pos_of_pos_of_lt_pi ht'.1 ht'.2).le _)) hB
  · rw [quarticArcKernel_zero p (le_of_not_ge hB)]
    exact quarticArcKernel_nonneg p ha

theorem quarticArcKernel_convex {p : ℝ} (hp : 0 ≤ p) :
    ConvexOn ℝ (Ioi 0) (quarticArcKernel p) := by
  have hPi := Real.pi_pos
  let K := quarticArcKernel p
  have hCore {s t a b : ℝ} (hs : 0 < s) (ht : 0 < t)
      (hS : s ≤ Real.pi / 2) (hT : t ≤ Real.pi / 2)
      (ha : 0 ≤ a) (hb : 0 ≤ b) (hAB : a + b = 1) :
      K (a * s + b * t) ≤ a * K s + b * K t := by
    have hMin : 0 < min s t := lt_min hs ht
    have hC := arcKernelInterior_convex hp hMin
    have h := hC.2 ⟨min_le_left _ _, hS⟩ ⟨min_le_right _ _, hT⟩ ha hb hAB
    have hUpper : a * s + b * t ≤ Real.pi / 2 := by
      nlinarith only [mul_le_mul_of_nonneg_left hS ha, mul_le_mul_of_nonneg_left hT hb,
        congrArg ((Real.pi / 2) * ·) hAB]
    simpa only [smul_eq_mul, quarticArcKernel, K, if_pos hS, if_pos hT, if_pos hUpper] using h
  have hMixed {s t a b : ℝ} (hs : 0 < s) (hS : s ≤ Real.pi / 2) (hT : Real.pi / 2 ≤ t)
      (ha : 0 ≤ a) (hb : 0 ≤ b) (hAB : a + b = 1) :
      K (a * s + b * t) ≤ a * K s + b * K t := by
    have hPos : 0 < a * s + b * (Real.pi / 2) := by
      rcases ha.eq_or_lt with h | h
      · rw [← h, zero_mul, zero_add]
        have hb₁ : b = 1 := by linarith only [hAB, h]
        rw [hb₁, one_mul]
        positivity
      · exact add_pos_of_pos_of_nonneg (mul_pos h hs) (by positivity)
    have hRange : a * s + b * (Real.pi / 2) ≤ a * s + b * t :=
      add_le_add_right (mul_le_mul_of_nonneg_left hT hb) _
    have hMono := quarticArcKernel_antitone hp hPos (hPos.trans_le hRange) hRange
    have hC := hCore hs (by positivity : 0 < Real.pi / 2) hS le_rfl ha hb hAB
    change K (a * s + b * t) ≤ K (a * s + b * (Real.pi / 2)) at hMono
    rw [show K (Real.pi / 2) = 0 from quarticArcKernel_zero p le_rfl] at hC
    rw [show K t = 0 from quarticArcKernel_zero p hT]
    exact hMono.trans hC
  refine ⟨convex_Ioi _, ?_⟩
  intro s hs t ht a b ha hb hAB
  change K (a * s + b * t) ≤ a * K s + b * K t
  by_cases hS : s ≤ Real.pi / 2
  · by_cases hT : t ≤ Real.pi / 2
    · exact hCore hs ht hS hT ha hb hAB
    · exact hMixed hs hS (le_of_not_ge hT) ha hb hAB
  · by_cases hT : t ≤ Real.pi / 2
    · simpa only [add_comm] using hMixed ht hT (le_of_not_ge hS) hb ha (by linarith only [hAB])
    · have hAbove : Real.pi / 2 ≤ a * s + b * t := by
        nlinarith only [mul_le_mul_of_nonneg_left (le_of_not_ge hS) ha,
          mul_le_mul_of_nonneg_left (le_of_not_ge hT) hb, congrArg ((Real.pi / 2) * ·) hAB]
      simp only [K, quarticArcKernel_zero p hAbove, quarticArcKernel_zero p (le_of_not_ge hS),
        quarticArcKernel_zero p (le_of_not_ge hT), mul_zero, add_zero, le_refl]

theorem quarticArcKernel_continuousOn {p : ℝ} (hp : 0 ≤ p) :
    ContinuousOn (quarticArcKernel p) (Ioi 0) := by
  simpa only [interior_Ioi] using (quarticArcKernel_convex hp).continuousOn_interior

theorem quarticArcKernel_value (p : ℝ) {t : ℝ} (ht : 0 < t) (htL : t ≤ Real.pi / 2) :
    quarticArcKernel p t = Real.cos t / Real.sin t ^ (p + 1) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi ht (by linarith only [htL, Real.pi_pos])
  rw [quarticArcKernel, if_pos htL, arcKernelInterior, Real.rpow_neg hs.le, div_eq_mul_inv]

theorem quarticArcKernel_slice_eq {p θ : ℝ} (hp : 0 < p) (hθ : 0 < θ) (hθL : θ ≤ Real.pi / 2) :
    2 * (∫ v in (0 : ℝ)..(Real.pi / 2), crossSlice (quarticArcKernel p) θ v) =
      Real.sin θ ^ (-p) *
        (if θ < Real.pi / 4 then (2 * Real.cos θ) ^ (-p) *
          (3 * (1 - Real.sin (2 * θ) ^ p) / (2 * p) +
            θ * (Real.cos (2 * θ) / Real.sin (2 * θ))) else 0) := by
  let L := Real.pi / 2
  let K := quarticArcKernel p
  have hI := crossSlice_integral hθ hθL (quarticArcKernel_continuousOn hp.le)
    (fun _ ht => quarticArcKernel_zero p ht)
  change (∫ v in (0 : ℝ)..L, crossSlice K θ v) =
    θ / 2 * K (2 * θ) + (3 / 4) * ∫ v in (2 * θ)..(2 * L), K v at hI
  change 2 * (∫ v in (0 : ℝ)..L, crossSlice K θ v) = _
  rw [hI]
  by_cases hSmall : θ < Real.pi / 4
  · have hθ₂ : 2 * θ ≤ L := by dsimp [L]; linarith only [hSmall]
    have hSin₂ := Real.sin_pos_of_pos_of_lt_pi (show 0 < 2 * θ by positivity)
      (by linarith only [Real.pi_pos, hSmall])
    have hExact : (∫ v in (2 * θ)..(2 * L), K v) = (Real.sin (2 * θ) ^ (-p) - 1) / p := by
      let F (v : ℝ) := -(Real.sin v ^ (-p)) / p
      have hDer (v : ℝ) (hv : v ∈ Icc (2 * θ) L) : HasDerivAt F (K v) v := by
        have hv₀ : 0 < v := by linarith only [hv.1, hθ]
        have hSin := Real.sin_pos_of_pos_of_lt_pi hv₀ (by dsimp [L] at hv; linarith only [Real.pi_pos, hv.2])
        have hPow := ((Real.hasDerivAt_sin v).rpow_const (p := -p) (Or.inl hSin.ne')).neg.div_const p
        convert hPow using 1
        dsimp only [K]
        rw [quarticArcKernel, if_pos hv.2, arcKernelInterior, show -p - 1 = -(p + 1) by ring]
        field_simp [hp.ne']
      have hInt {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : IntervalIntegrable K volume a b :=
        ((quarticArcKernel_continuousOn hp.le).mono (by
          rw [uIcc_of_le hab]
          exact fun _ hx => ha.trans_le hx.1)).intervalIntegrable
      have hL₀ : 0 < L := by dsimp [L]; positivity
      have hL₂ : L ≤ 2 * L := by linarith
      have hLZ : (∫ v in L..(2 * L), K v) = 0 := by
        rw [← intervalIntegral.integral_zero]
        apply intervalIntegral.integral_congr
        intro v hv
        rw [uIcc_of_le hL₂] at hv
        exact quarticArcKernel_zero p hv.1
      rw [← intervalIntegral.integral_add_adjacent_intervals (hInt (by positivity) hθ₂) (hInt hL₀ hL₂),
        hLZ, add_zero, intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun v hv => hDer v (by simpa only [uIcc_of_le hθ₂] using hv)) (hInt (by positivity) hθ₂)]
      simp only [F, L, Real.sin_pi_div_two, Real.one_rpow]
      ring
    have hS := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith only [hθL, Real.pi_pos])
    have hC : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith only [Real.pi_pos, hθ],
      by linarith only [Real.pi_pos, hSmall]⟩
    have hFactor : Real.sin θ ^ (-p) * (2 * Real.cos θ) ^ (-p) = Real.sin (2 * θ) ^ (-p) := by
      rw [← Real.mul_rpow hS.le (by positivity), Real.sin_two_mul]
      congr 1
      ring
    have hK : K (2 * θ) = Real.cos (2 * θ) / Real.sin (2 * θ) ^ (p + 1) :=
      quarticArcKernel_value p (by positivity) hθ₂
    rw [if_pos hSmall, ← mul_assoc, hFactor, hExact, hK]
    rw [Real.rpow_add hSin₂, Real.rpow_one]
    simp only [Real.rpow_neg hSin₂.le]
    field_simp [hSin₂.ne', hp.ne', (Real.rpow_pos_of_pos hSin₂ p).ne']
    ring
  · have hLarge : L ≤ 2 * θ := by dsimp [L]; linarith only [le_of_not_gt hSmall]
    have hZ : (∫ v in (2 * θ)..(2 * L), K v) = 0 := by
      rw [← intervalIntegral.integral_zero]
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le (mul_le_mul_of_nonneg_left hθL (by norm_num : (0 : ℝ) ≤ 2))] at hv
      exact quarticArcKernel_zero p (hLarge.trans hv.1)
    have hK : K (2 * θ) = 0 := quarticArcKernel_zero p hLarge
    simp only [if_neg hSmall, hK, hZ, mul_zero, add_zero]

end ACS12.HighCurrent

end QuarticArcKernel

section QuarticBarycenterBounds

namespace ACS12.HighCurrent

open Set

theorem quarticBarycenter_current {x β D H J : ℝ}
    (hx : 0 ≤ x) (hβ : x < β) (hH : 0 < H) (hId : D * (β + x) = H)
    (hBounds : D * β ^ 2 / Real.sqrt (β - x) ≤ J) :
    0 ≤ J ∧ H ^ 2 * β ≤ J ^ 2 * ((1 - x / β) * (1 + x / β) ^ 2) := by
  have hβ₀ : 0 < β := hx.trans_lt hβ
  have hDx : 0 < β + x := add_pos_of_pos_of_nonneg hβ₀ hx
  have hD : 0 < D := pos_of_mul_pos_left (hId.symm ▸ hH) hDx.le
  have hS := Real.sqrt_pos.mpr (sub_pos.mpr hβ)
  have hJ₀ : 0 ≤ J := (div_pos (mul_pos hD (sq_pos_of_pos hβ₀)) hS).le.trans hBounds
  have hSq := pow_le_pow_left₀ (by positivity : 0 ≤ D * β ^ 2 / Real.sqrt (β - x)) hBounds 2
  rw [div_pow, Real.sq_sqrt (sub_nonneg.mpr hβ.le), div_le_iff₀ (sub_pos.mpr hβ)] at hSq
  refine ⟨hJ₀, ?_⟩
  apply (mul_le_mul_iff_left₀ (pow_pos hβ₀ 3)).mp
  rw [← hId]
  have h := mul_le_mul_of_nonneg_right hSq (sq_nonneg (β + x))
  convert h using 1
  · ring
  · field_simp [hβ₀.ne']

private theorem ratio_denominator_bound {v : ℝ} (hv : 0 ≤ v) :
    (1 - v) * (1 + v) ^ 2 ≤ 32 / 27 := by
  nlinarith only [mul_nonneg (sq_nonneg (v - 1 / 3)) (show 0 ≤ v + 5 / 3 by linarith)]

theorem quarticBarycenter_ratio_mean {x β D H J : ℝ}
    (hx : 0 ≤ x) (hβ : x < β) (hH : 56 / 81 ≤ H) (hId : D * (β + x) = H)
    (hBounds : D * β ^ 2 / Real.sqrt (β - x) ≤ J) (hJ : J < 629 / 2000) :
    β < 1 / 4 := by
  have hH₀ : 0 < H := by linarith only [hH]
  have hβ₀ := hx.trans_lt hβ
  have hV := quarticBarycenter_current hx hβ hH₀ hId hBounds
  have hDen := ratio_denominator_bound (div_nonneg hx hβ₀.le)
  have hSqJ := pow_lt_pow_left₀ hJ hV.1 (by decide : (2 : ℕ) ≠ 0)
  have hSqH := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 56 / 81) hH 2
  by_contra! hBad
  have hLo := mul_le_mul hSqH hBad (by norm_num : (0 : ℝ) ≤ 1 / 4) (sq_nonneg H)
  have hHi := mul_le_mul_of_nonneg_left hDen (sq_nonneg J)
  nlinarith only [hV.2, hSqJ, hLo, hHi]

private theorem count_denominator_bound {v : ℝ} (hv₀ : 0 ≤ v) (hv₁ : v ≤ 1) :
    (1 - v) ^ 2 * (1 + v) ^ 5 ≤ (4 / 7 : ℝ) ^ 2 * (10 / 7 : ℝ) ^ 5 := by
  let f (v : ℝ) := (1 - v) ^ 2 * (1 + v) ^ 5
  have hD (v : ℝ) : HasDerivAt f ((1 - v) * (1 + v) ^ 4 * (3 - 7 * v)) v := by
    have h₁ := ((hasDerivAt_id v).const_sub 1).pow 2
    have h₂ := ((hasDerivAt_id v).const_add 1).pow 5
    refine (h₁.mul h₂).congr_deriv ?_
    simp only [id_eq, Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat, mul_one, pow_one]
    ring
  have hM : MonotoneOn f (Icc 0 (3 / 7)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun z _ => (hD z).continuousAt.continuousWithinAt
    · exact fun z _ => (hD z).differentiableAt.differentiableWithinAt
    · intro z hz
      have hz' : z ∈ Icc (0 : ℝ) (3 / 7) := interior_subset hz
      rw [(hD z).deriv]
      exact mul_nonneg (mul_nonneg (by linarith only [hz'.2]) (by positivity)) (by linarith only [hz'.2])
  have hA : AntitoneOn f (Icc (3 / 7) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun z _ => (hD z).continuousAt.continuousWithinAt
    · exact fun z _ => (hD z).differentiableAt.differentiableWithinAt
    · intro z hz
      have hz' : z ∈ Icc (3 / 7 : ℝ) 1 := interior_subset hz
      rw [(hD z).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith only [hz'.2]) (by positivity))
        (by linarith only [hz'.1])
  have hTop : f v ≤ f (3 / 7) := by
    rcases le_total v (3 / 7) with h | h
    · exact hM ⟨hv₀, h⟩ (by norm_num) h
    · exact hA (by norm_num) ⟨h, hv₁⟩ h
  change f v ≤ _
  simpa only [f, show 1 - (3 / 7 : ℝ) = 4 / 7 by norm_num, show 1 + (3 / 7 : ℝ) = 10 / 7 by norm_num] using hTop

theorem quarticBarycenter_count_lower {x β D H J : ℝ}
    (hx : 0 ≤ x) (hβ : x < β) (hH : 0 < H) (hId : D * (β + x) = H)
    (hHarm : D ≤ β) (hBounds : D * β ^ 2 / Real.sqrt (β - x) ≤ J) :
    quarticCountConstant * H ^ (5 / 4 : ℝ) ≤ J := by
  let v := x / β
  let A := (1 - v) * (1 + v) ^ 2
  let C := (4 / 7 : ℝ) ^ 2 * (10 / 7 : ℝ) ^ 5
  have hβ₀ := hx.trans_lt hβ
  have hv₀ : 0 ≤ v := div_nonneg hx hβ₀.le
  have hv₁ : v < 1 := (div_lt_one hβ₀).mpr hβ
  have hA : 0 ≤ A := by dsimp only [A]; positivity [sub_nonneg.mpr hv₁.le]
  obtain ⟨hJ, hHJ⟩ := quarticBarycenter_current hx hβ hH hId hBounds
  change H ^ 2 * β ≤ J ^ 2 * A at hHJ
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ H ^ 2 * β) hHJ 2
  have hDen := count_denominator_bound hv₀ hv₁.le
  have hId' : D * (β + x) = H := hId
  have hHβ : H ≤ β ^ 2 * (1 + v) := by
    have hβEq : β ^ 2 * (1 + v) = β * (β + x) := by
      dsimp only [v]
      field_simp [hβ₀.ne']
    rw [← hId', hβEq]
    have h := mul_le_mul_of_nonneg_right hHarm (show 0 ≤ β + x by positivity)
    exact h
  have h₁ := mul_le_mul_of_nonneg_left hHβ (show 0 ≤ H ^ 4 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 1 + v)
  have h₃ := mul_le_mul_of_nonneg_left hDen (show 0 ≤ J ^ 4 by positivity)
  have hJ4 : H ^ 5 ≤ J ^ 4 * C := by
    dsimp only [A] at h₂
    change J ^ 4 * ((1 - v) ^ 2 * (1 + v) ^ 5) ≤ J ^ 4 * C at h₃
    linarith only [h₁, h₂, h₃]
  have hC : 0 < C := by dsimp only [C]; positivity
  have hC₄ : quarticCountConstant ^ 4 * C = 1 := by
    unfold quarticCountConstant
    dsimp only [C]
    rw [mul_pow, show Real.sqrt (7 / 4) ^ 4 = ((Real.sqrt (7 / 4)) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7 / 4),
      ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 7 / 10)]
    norm_num [Real.rpow_natCast]
  have hPow : (quarticCountConstant * H ^ (5 / 4 : ℝ)) ^ 4 * C = H ^ 5 := by
    rw [mul_pow, ← Real.rpow_mul_natCast hH.le, show (5 / 4 : ℝ) * (4 : ℕ) = 5 by norm_num,
      Real.rpow_ofNat, mul_right_comm, hC₄, one_mul]
  have hUpper := (mul_le_mul_iff_left₀ hC).mp (hPow.trans_le hJ4)
  have hPos : 0 ≤ quarticCountConstant * H ^ (5 / 4 : ℝ) := by
    unfold quarticCountConstant
    positivity
  exact (pow_le_pow_iff_left₀ hPos hJ (by decide : (4 : ℕ) ≠ 0)).mp hUpper

end ACS12.HighCurrent

end QuarticBarycenterBounds

section QuarticCountIncident

namespace ACS12.HighCurrent

open Set Real

theorem quarticCount_incident_gain {r q z : ℝ} (hr : r ∈ Icc 0 1) (hq : 0 < q)
    (hqCap : q ≤ 3 / 4) (hz : z ∈ Icc 0 (9 / 25)) :
    (3 / 4) * (2 / 3 : ℝ) ^ (r / 4) * Real.sqrt (1 - z) -
      q * (2 * q) ^ (-(r / 4)) * Real.sqrt (1 - z) ≥
        (3 / 4) * (9 / 10) * (4 / 5) * (3 / 4 - q) := by
  let a := r / 4
  let Q : ℝ := 3 / 4
  let u := q / Q
  let B := (2 / 3 : ℝ) ^ a
  let S := Real.sqrt (1 - z)
  have hQ : 0 < Q := by norm_num [Q]
  have hu : 0 < u := div_pos hq hQ
  have hu₁ : u ≤ 1 := (div_le_one hQ).mpr hqCap
  have ha₀ : 0 ≤ a := div_nonneg hr.1 (by norm_num)
  have ha₁ : a ≤ 1 / 4 := div_le_div_of_nonneg_right hr.2 (by norm_num)
  have hqEq : Q * u = q := by unfold u; field_simp [hQ.ne']
  have hBase : 2 * q = (3 / 2 : ℝ) * u := by
    rw [← hqEq]
    unfold Q
    ring
  have hPow : (3 / 2 : ℝ) ^ (-a) = B := by
    unfold B
    rw [Real.rpow_neg_eq_inv_rpow, show (3 / 2 : ℝ)⁻¹ = 2 / 3 by norm_num]
  have huPow : u ^ (1 - a) = u * u ^ (-a) := by
    rw [sub_eq_add_neg, Real.rpow_add hu, Real.rpow_one]
  have hIncident : q * (2 * q) ^ (-a) = Q * B * u ^ (1 - a) := by
    rw [hBase, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3 / 2) hu.le, hPow, huPow, ← hqEq]
    ring
  have hTangent := rpow_one_add_le_one_add_mul_self (s := u - 1) (p := 1 - a)
    (by linarith only [hu]) (by linarith only [ha₁]) (by linarith only [ha₀])
  rw [show 1 + (u - 1) = u by ring] at hTangent
  have hGain : (3 / 4) * (1 - u) ≤ 1 - u ^ (1 - a) := by
    have h := mul_le_mul_of_nonneg_right (show (3 / 4 : ℝ) ≤ 1 - a by linarith only [ha₁])
      (sub_nonneg.mpr hu₁)
    linarith only [h,hTangent]
  have hB : (9 / 10 : ℝ) ≤ B :=
    quarticCount_twoThirds_quarter_lower.le.trans
      (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ha₁)
  have hS : (4 / 5 : ℝ) ≤ S := by
    have hSq : (4 / 5 : ℝ) ^ 2 ≤ 1 - z := by linarith only [hz.2]
    unfold S
    exact (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 5)).symm.le.trans
      (Real.sqrt_le_sqrt hSq)
  have hCoeff : (9 / 10 : ℝ) * (4 / 5) ≤ B * S :=
    mul_le_mul hB hS (by norm_num) ((by norm_num : (0 : ℝ) ≤ 9 / 10).trans hB)
  have hDiff : Q * (1 - u) = Q - q := by rw [mul_sub, mul_one, hqEq]
  change (3 / 4) * (9 / 10) * (4 / 5) * (Q - q) ≤ Q * B * S - q * (2 * q) ^ (-a) * S
  rw [hIncident, ← hDiff]
  calc
    _ = ((9 / 10 : ℝ) * (4 / 5)) * Q * ((3 / 4) * (1 - u)) := by ring
    _ ≤ B * S * Q * ((3 / 4) * (1 - u)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoeff hQ.le)
        (mul_nonneg (by norm_num) (sub_nonneg.mpr hu₁))
    _ ≤ B * S * Q * (1 - u ^ (1 - a)) :=
      mul_le_mul_of_nonneg_left hGain (mul_nonneg (mul_nonneg
        ((by norm_num : (0 : ℝ) ≤ 9 / 10).trans hB) (Real.sqrt_nonneg _)) hQ.le)
    _ = _ := by ring

end ACS12.HighCurrent

end QuarticCountIncident

section QuarticMaximumHump

namespace ACS12.HighCurrent

open Set MeasureTheory

noncomputable def quarticHump (x B z : ℝ) : ℝ :=
  max 0 (z ^ 2 * (1 - (x + z ^ 2) / B))

theorem quarticHump_continuous (x B : ℝ) : Continuous (quarticHump x B) := by
  unfold quarticHump
  fun_prop

theorem quarticHump_nonneg (x B z : ℝ) : 0 ≤ quarticHump x B z := le_max_left _ _

theorem quarticHump_height {x B : ℝ} (hB : 0 < B) (z : ℝ) :
    quarticHump x B z ≤ (B - x) ^ 2 / (4 * B) := by
  unfold quarticHump
  apply max_le (by positivity)
  apply (le_div_iff₀ (by positivity : 0 < 4 * B)).mpr
  have hEq : z ^ 2 * (1 - (x + z ^ 2) / B) * (4 * B) = 4 * z ^ 2 * (B - x - z ^ 2) := by
    field_simp [hB.ne']
    ring
  rw [hEq]
  nlinarith only [sq_nonneg (B - x - 2 * z ^ 2)]

theorem quarticHump_min {x B a b c : ℝ} (hB : 0 < B)
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    min (quarticHump x B a) (quarticHump x B c) ≤ quarticHump x B b := by
  have hba := pow_le_pow_left₀ ha hab 2
  have hcb := pow_le_pow_left₀ (ha.trans hab) hbc 2
  by_cases h : 2 * b ^ 2 ≤ B - x
  · apply (min_le_left _ _).trans
    unfold quarticHump
    apply max_le_max_left
    apply (mul_le_mul_iff_left₀ hB).mp
    have hh := mul_nonneg (sub_nonneg.mpr hba) (show 0 ≤ B - x - b ^ 2 - a ^ 2 by linarith)
    field_simp [hB.ne']
    nlinarith only [hh]
  · apply (min_le_right _ _).trans
    unfold quarticHump
    apply max_le_max_left
    apply (mul_le_mul_iff_left₀ hB).mp
    have hh := mul_nonneg (sub_nonneg.mpr hcb) (show 0 ≤ c ^ 2 + b ^ 2 - (B - x) by linarith [le_of_not_ge h])
    field_simp [hB.ne']
    nlinarith only [hh]

private theorem quarticHump_integral {x B Z : ℝ} (hx : 0 < x) (hB : x < B) :
    (∫ z in (0 : ℝ)..Z, quarticHump x B z / (x + z ^ 2)) ≤
      (2 / 3) * Real.sqrt B - Real.sqrt x + x * Real.sqrt x / (3 * B) := by
  let b := Real.sqrt (B - x)
  let f (z : ℝ) := quarticHump x B z / (x + z ^ 2)
  let W (z : ℝ) := Real.sqrt (x + z ^ 2)
  let primitive (z : ℝ) := W z - (W z) ^ 3 / (3 * B)
  let g (z : ℝ) := z / W z * (1 - (x + z ^ 2) / B)
  have hB₀ : 0 < B := hx.trans hB
  have hSq (z : ℝ) : W z ^ 2 = x + z ^ 2 := Real.sq_sqrt (by positivity)
  have hW (z : ℝ) : 0 < W z := Real.sqrt_pos.mpr (by positivity)
  have hb : 0 < b := Real.sqrt_pos.mpr (sub_pos.mpr hB)
  have hb₂ : b ^ 2 = B - x := Real.sq_sqrt (sub_nonneg.mpr hB.le)
  have hC : Continuous f :=
    (quarticHump_continuous x B).div (by fun_prop) (fun z => (show 0 < x + z ^ 2 by positivity).ne')
  have hC' : Continuous g := by
    have hc : Continuous W := by unfold W; fun_prop
    exact (continuous_id.div hc (fun z => (hW z).ne')).mul (by fun_prop)
  have hLower (z : ℝ) : 0 ≤ f z := div_nonneg (quarticHump_nonneg _ _ _) (by positivity)
  have hMain : (∫ z in (0 : ℝ)..Z, f z) ≤ ∫ z in (0 : ℝ)..b, f z := by
    by_cases h : Z ≤ b
    · have hAdd := intervalIntegral.integral_add_adjacent_intervals
        (hC.intervalIntegrable (μ := volume) 0 Z) (hC.intervalIntegrable (μ := volume) Z b)
      linarith only [hAdd, intervalIntegral.integral_nonneg (μ := volume) h (fun z _ => hLower z)]
    · have hbZ := le_of_not_ge h
      have hZero : (∫ z in b..Z, f z) = 0 := by
        rw [← intervalIntegral.integral_zero]
        apply intervalIntegral.integral_congr
        intro z hz
        rw [uIcc_of_le hbZ] at hz
        have hz₂ := pow_le_pow_left₀ hb.le hz.1 2
        unfold f quarticHump
        have hSign : 1 - (x + z ^ 2) / B ≤ 0 := by
          apply sub_nonpos.mpr
          exact (one_le_div hB₀).mpr (by linarith only [hb₂, hz₂])
        rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg z) hSign), zero_div]
      have hAdd := intervalIntegral.integral_add_adjacent_intervals
        (hC.intervalIntegrable (μ := volume) 0 b) (hC.intervalIntegrable (μ := volume) b Z)
      linarith only [hAdd, hZero]
  apply hMain.trans
  have hUp : (∫ z in (0 : ℝ)..b, f z) ≤ ∫ z in (0 : ℝ)..b, g z := by
    apply intervalIntegral.integral_mono_on hb.le (hC.intervalIntegrable _ _) (hC'.intervalIntegrable _ _)
    intro z hz
    have hz₂ := pow_le_pow_left₀ hz.1 hz.2 2
    have hSign : 0 ≤ 1 - (x + z ^ 2) / B := by
      apply sub_nonneg.mpr
      exact (div_le_one hB₀).mpr (by linarith only [hb₂, hz₂])
    have hRatio : z / W z ≤ 1 := (div_le_one (hW z)).mpr (Real.le_sqrt_of_sq_le (by linarith only [hx]))
    have hR₀ := div_nonneg hz.1 (hW z).le
    have hR := mul_le_mul_of_nonneg_left hRatio hR₀
    rw [← pow_two, div_pow, hSq, mul_one] at hR
    unfold f quarticHump g
    rw [max_eq_right (mul_nonneg (sq_nonneg z) hSign), mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right hR hSign
  apply hUp.trans
  have hDer (z : ℝ) : HasDerivAt primitive (g z) z := by
    have h := ((hasDerivAt_id z).pow 2).const_add x
    have h₀ := h.sqrt (show x + z ^ 2 ≠ 0 by positivity)
    refine (h₀.sub ((h₀.pow 3).div_const (3 * B))).congr_deriv ?_
    simp only [g, W, Pi.pow_apply, id_eq, Nat.reduceSub, pow_one, mul_one, Nat.cast_ofNat]
    rw [Real.sq_sqrt (by positivity : 0 ≤ x + z ^ 2)]
    field_simp [(hW z).ne', hB₀.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hDer z) (hC'.intervalIntegrable _ _)]
  have hWb : W b = Real.sqrt B := by unfold W; rw [hb₂]; congr 1; ring
  have hW0 : W 0 = Real.sqrt x := by simp [W]
  have hCube {v : ℝ} (hv : 0 ≤ v) : Real.sqrt v ^ 3 = v * Real.sqrt v := by
    rw [pow_succ, Real.sq_sqrt hv]
  unfold primitive
  rw [hW0, hWb, hCube hx.le, hCube hB₀.le]
  field_simp [hB₀.ne']
  linarith

theorem quarticHump_arc_integral {x B a b : ℝ} {z : ℝ → ℝ}
    (hx : 0 < x) (hB : x < B) (hab : a ≤ b)
    (hZ : ContinuousOn z (Icc a b))
    (hD : ∀ s ∈ Icc a b, HasDerivAt z (-(x + z s ^ 2)) s)
    (_hZa : 0 ≤ z a) (hZb : z b = 0) :
    (∫ s in a..b, quarticHump x B (z s)) ≤
      (2 / 3) * Real.sqrt B - Real.sqrt x + x * Real.sqrt x / (3 * B) := by
  let f (v : ℝ) := quarticHump x B v / (x + v ^ 2)
  have hF : Continuous f := (quarticHump_continuous x B).div (by fun_prop)
    (fun v => (show 0 < x + v ^ 2 by positivity).ne')
  have hSub := intervalIntegral.integral_comp_mul_deriv
    (fun t ht => hD t (by simpa only [uIcc_of_le hab] using ht))
    (show ContinuousOn (fun s => -(x + z s ^ 2)) (uIcc a b) by rw [uIcc_of_le hab]; fun_prop) hF
  have hLeft : (∫ s in a..b, (f ∘ z) s * (-(x + z s ^ 2))) =
      -(∫ s in a..b, quarticHump x B (z s)) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro s _
    simp only [Function.comp_apply, f]
    field_simp [show x + z s ^ 2 ≠ 0 by positivity]
  rw [hLeft, hZb, intervalIntegral.integral_symm 0 (z a)] at hSub
  rw [neg_injective hSub]
  exact quarticHump_integral hx hB

end ACS12.HighCurrent

end QuarticMaximumHump

section QuarticPhysicalCross

namespace ACS12.Configuration

open Finset HighCurrent
set_option backward.isDefEq.respectTransparency false

noncomputable def shorterHalfAngle {n : ℕ} {p : ℝ} (F : Configuration n p) (r j : Fin n) : ℝ :=
  min (halfArc F.currentAngles r j) (Real.pi - halfArc F.currentAngles r j)

theorem shorterHalfAngle_range {n : ℕ} {p : ℝ} (F : Configuration n p)
    {r j : Fin n} (hj : j ≠ r) :
    0 < F.shorterHalfAngle r j ∧ F.shorterHalfAngle r j ≤ Real.pi / 2 := by
  have h := halfArc_mem F.currentAngles_strictMono F.currentAngles_nonneg F.currentAngles_lt_two_pi hj
  refine ⟨lt_min h.1 (sub_pos.mpr h.2), ?_⟩
  rw [shorterHalfAngle]
  by_cases hθ : halfArc F.currentAngles r j ≤ Real.pi / 2
  · exact (min_le_left _ _).trans hθ
  · exact (min_le_right _ _).trans (by linarith only [le_of_not_ge hθ])

theorem shorterHalfAngle_chord {n : ℕ} {p : ℝ} (F : Configuration n p)
    {r j : Fin n} (hj : j ≠ r) :
    F.currentChord r j = (2 * F.radius) * Real.sin (F.shorterHalfAngle r j) := by
  have h := halfArc_mem F.currentAngles_strictMono F.currentAngles_nonneg F.currentAngles_lt_two_pi hj
  rw [currentChord, F.chord_eq_halfArc F.currentAngles F.currentOrder (fun k => F.phase_eq (F.currentOrder k)) h]
  unfold shorterHalfAngle
  rcases le_total (halfArc F.currentAngles r j) (Real.pi - halfArc F.currentAngles r j) with hOrd | hOrd
  · rw [min_eq_left hOrd]
  · rw [min_eq_right hOrd, Real.sin_pi_sub]

variable {n : ℕ} {p : ℝ} (F : Configuration n p)

private theorem nonincident_cut_le_arc_sum (r : Fin n) :
    let D := 2 * F.radius
    let E := (univ : Finset (Fin n)).erase r
    let A := E.filter (fun i => Real.pi / 2 < halfArc F.currentAngles r i)
    let B := E.filter (fun j => halfArc F.currentAngles r j < Real.pi / 2)
    let t (i : Fin n) := Real.pi - halfArc F.currentAngles r i
    let s (j : Fin n) := halfArc F.currentAngles r j
    let m := F.currentMasses
    F.nonincidentCurrent r ≤ D ^ 2 / D ^ (p + 1) *
      ∑ i ∈ A, ∑ j ∈ B, (m i / D) * (m j / D) * quarticArcKernel p (t i + s j) := by
  dsimp only
  let D := 2 * F.radius
  let E := (univ : Finset (Fin n)).erase r
  let t (i : Fin n) := Real.pi - halfArc F.currentAngles r i
  let s (j : Fin n) := halfArc F.currentAngles r j
  let m := F.currentMasses
  let g (i j : Fin n) :=
    D ^ 2 / D ^ (p + 1) * ((m i / D) * (m j / D) * quarticArcKernel p (t i + s j))
  have hD : 0 < D := mul_pos zero_lt_two F.radius_pos
  have hArc (j : Fin n) (hj : j ∈ E) : s j ∈ Set.Ioo 0 Real.pi :=
    halfArc_mem F.currentAngles_strictMono F.currentAngles_nonneg F.currentAngles_lt_two_pi (mem_erase.mp hj).1
  have hNon (i j : Fin n) (hi : i ∈ E) (hj : j ∈ E) : 0 ≤ g i j := by
    have ht : 0 < t i := sub_pos.mpr (hArc i hi).2
    have hs := (hArc j hj).1
    have hK := quarticArcKernel_nonneg p (add_pos ht hs)
    have hm₁ : 0 < m i := F.mass_pos _
    have hm₂ : 0 < m j := F.mass_pos _
    unfold g
    positivity
  have hPair (i : Fin n) (hi : i ∈ E) (j : Fin n) (hj : j ∈ E) :
      F.currentEdges i j * cutIndicator (F.currentAngles i) (F.currentAngles j) (F.currentAngles r) ≤
        if Real.pi / 2 < s i then (if s j < Real.pi / 2 then g i j else 0) else 0 := by
    have hR : 0 ≤ if Real.pi / 2 < s i then (if s j < Real.pi / 2 then g i j else 0) else 0 := by
      split_ifs <;> first | exact hNon i j hi hj | exact le_rfl
    by_cases hij : i = j
    · rw [hij, F.currentEdges_diagonal, zero_mul]
      simpa only [hij] using hR
    by_cases hShort : halfArc F.currentAngles i j < Real.pi / 2
    · rcases cutIndicator_zero_or_one (F.currentAngles i) (F.currentAngles j) (F.currentAngles r) with h | h
      · rwa [h, mul_zero]
      · have hGeo := crossing_cut_halfArcs F.currentAngles F.currentAngles_strictMono
          F.currentAngles_nonneg F.currentAngles_lt_two_pi (mem_erase.mp hi).1 (mem_erase.mp hj).1 hij hShort h
        have hArcIJ := halfArc_mem F.currentAngles_strictMono F.currentAngles_nonneg
          F.currentAngles_lt_two_pi (Ne.symm hij)
        have hθ : t i + s j = halfArc F.currentAngles i j := hGeo.2.2.symm
        rw [h, mul_one, if_pos hGeo.1, if_pos hGeo.2.1, F.currentEdge_chord hij hShort,
          F.chord_eq_halfArc F.currentAngles F.currentOrder (fun k => F.phase_eq (F.currentOrder k)) hArcIJ]
        unfold g
        rw [hθ, quarticArcKernel_value p hArcIJ.1 hShort.le, Real.mul_rpow hD.le
          (Real.sin_pos_of_pos_of_lt_pi hArcIJ.1 hArcIJ.2).le]
        change m i * m j * Real.cos (halfArc F.currentAngles i j) /
            (D ^ (p + 1) * Real.sin (halfArc F.currentAngles i j) ^ (p + 1)) ≤ _
        have hSi := Real.rpow_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hArcIJ.1 hArcIJ.2) (p + 1)
        have hDp := Real.rpow_pos_of_pos hD (p + 1)
        apply le_of_eq
        field_simp [hD.ne', hDp.ne', hSi.ne']
    · have hZero : F.currentEdges i j = 0 := by
        unfold currentEdges shorterCurrent
        rw [if_neg hij, if_neg hShort]
      rwa [hZero, zero_mul]
  have h := sum_le_sum (s := E) (fun i hi => sum_le_sum (s := E) (fun j hj => hPair i hi j hj))
  have hSum (i : Fin n) :
      (∑ j ∈ E, if Real.pi / 2 < s i then (if s j < Real.pi / 2 then g i j else 0) else 0) =
        if Real.pi / 2 < s i then ∑ j ∈ E.filter (fun j => s j < Real.pi / 2), g i j else 0 := by
    split_ifs <;> simp only [sum_filter, sum_const_zero]
  simp_rw [hSum, ← sum_filter] at h
  change F.nonincidentCurrent r ≤ _
  convert h using 1
  · rfl
  · simp only [g, s, mul_sum]
    rfl

/-- Bound the current of the nonincident crossings by the radial row of the marked body. -/
theorem radialUnitSource_quartic_crossing (hn : 2 ≤ n) (hp : 4 ≤ p)
    (o : Fin n) (hMax : ∀ j, F.mass j ≤ F.mass o) (r : Fin n) :
    let G := F.radialUnitSource hn o
    2 * G.nonincidentCurrent r ≤ ∑ j ∈ univ.erase r,
      G.currentMasses j / G.currentChord r j ^ p * quarticCrossBound p (G.shorterHalfAngle r j) := by
  let G := F.radialUnitSource hn o
  let D := 2 * G.radius
  let L := Real.pi / 2
  let K := quarticArcKernel p
  let E := (univ : Finset (Fin n)).erase r
  let s (j : Fin n) := halfArc G.currentAngles r j
  let t (j : Fin n) := Real.pi - s j
  let A := E.filter (fun j => L < s j)
  let B := E.filter (fun j => s j < L)
  let m (j : Fin n) := G.currentMasses j / D
  let C := D ^ 2 / D ^ (p + 1)
  have hD : 0 < D := mul_pos zero_lt_two G.radius_pos
  have hL : 0 < L := by dsimp only [L]; positivity
  have hp₁ : 1 ≤ p := by linarith only [hp]
  have hp₀ := zero_lt_one.trans_le hp₁
  have hArc (j : Fin n) (hj : j ∈ E) : s j ∈ Set.Ioo 0 Real.pi :=
    halfArc_mem G.currentAngles_strictMono G.currentAngles_nonneg G.currentAngles_lt_two_pi (mem_erase.mp hj).1
  have hA (j : Fin n) (hj : j ∈ A) : t j ∈ Set.Icc 0 L := by
    have h := mem_filter.mp hj
    exact ⟨(sub_pos.mpr (hArc j h.1).2).le, by dsimp [t, L] at *; linarith only [h.2]⟩
  have hB (j : Fin n) (hj : j ∈ B) : s j ∈ Set.Icc 0 L :=
    ⟨(hArc j (mem_filter.mp hj).1).1.le, (mem_filter.mp hj).2.le⟩
  have hFirstA (j : Fin n) (hj : j ∈ A) : m j ≤ t j := by
    have hjr : j ≠ r := (mem_erase.mp (mem_filter.mp hj).1).1
    apply (div_le_iff₀ hD).mpr
    rw [mul_comm _ D]
    exact (F.radialUnitSource_mass_le_chord hn hp₁ o hMax _ _ (G.currentOrder.injective.ne hjr)).trans
      (G.currentBackwardArc_root_chord hjr)
  have hFirstB (j : Fin n) (hj : j ∈ B) : m j ≤ s j := by
    have hjr : j ≠ r := (mem_erase.mp (mem_filter.mp hj).1).1
    apply (div_le_iff₀ hD).mpr
    rw [mul_comm _ D]
    exact (F.radialUnitSource_mass_le_chord hn hp₁ o hMax _ _ (G.currentOrder.injective.ne hjr)).trans
      (G.currentForwardArc_root_chord hjr)
  have hPackA (i : Fin n) (_ : i ∈ A) (j : Fin n) (_ : j ∈ A) (hij : i ≠ j) :
      m i ≤ |t i - t j| := by
    apply (div_le_iff₀ hD).mpr
    have h := (F.radialUnitSource_mass_le_chord hn hp₁ o hMax _ _ (G.currentOrder.injective.ne hij)).trans
      (G.currentBackwardArc_pair_chord r i j)
    have hEq : G.currentBackwardArc r i - G.currentBackwardArc r j = D * (t i - t j) := by
      dsimp only [currentBackwardArc, t, s, D]
      ring
    rw [hEq, abs_mul, abs_of_pos hD, mul_comm D] at h
    exact h
  have hPackB (i : Fin n) (_ : i ∈ B) (j : Fin n) (_ : j ∈ B) (hij : i ≠ j) :
      m i ≤ |s i - s j| := by
    apply (div_le_iff₀ hD).mpr
    have h := (F.radialUnitSource_mass_le_chord hn hp₁ o hMax _ _ (G.currentOrder.injective.ne hij)).trans
      (G.currentForwardArc_pair_chord r i j)
    have hEq : G.currentForwardArc r i - G.currentForwardArc r j = D * (s i - s j) := by
      dsimp only [currentForwardArc, s, D]
      ring
    rw [hEq, abs_mul, abs_of_pos hD, mul_comm D] at h
    exact h
  have hP := quartic_crossing_primitive A B t s m hL.le (quarticArcKernel_convex hp₀.le)
    (quarticArcKernel_continuousOn hp₀.le) (fun _ hz => quarticArcKernel_nonneg p hz)
    (quarticArcKernel_antitone hp₀.le) (fun j _ => div_pos (G.mass_pos _) hD)
    hA hB hFirstA hFirstB hPackA hPackB
  have hWeightedBound := (nonincident_cut_le_arc_sum G r).trans
    (mul_le_mul_of_nonneg_left hP (show 0 ≤ C by dsimp only [C]; positivity))
  let f (j : Fin n) := m j * ∫ v in (0 : ℝ)..L, crossSlice K (G.shorterHalfAngle r j) v
  have hEqA (j : Fin n) (hj : j ∈ A) : G.shorterHalfAngle r j = t j := by
    unfold shorterHalfAngle
    have h := (mem_filter.mp hj).2
    change L < s j at h
    exact min_eq_right (by dsimp only [t, L] at *; linarith only [h])
  have hEqB (j : Fin n) (hj : j ∈ B) : G.shorterHalfAngle r j = s j := by
    unfold shorterHalfAngle
    have h := (mem_filter.mp hj).2
    change s j < L at h
    exact min_eq_left (by dsimp only [L] at *; linarith only [h])
  have hAd : Disjoint A B := disjoint_left.mpr (fun j hj hjB =>
    lt_asymm (mem_filter.mp hj).2 (mem_filter.mp hjB).2)
  have hSubset : A ∪ B ⊆ E := Finset.union_subset (filter_subset _ _) (filter_subset _ _)
  have hf (j : Fin n) (hj : j ∈ E) : 0 ≤ f j := by
    have hθ := (G.shorterHalfAngle_range (mem_erase.mp hj).1).1
    exact mul_nonneg (div_pos (G.mass_pos _) hD).le (intervalIntegral.integral_nonneg hL.le
      (fun v _ => crossSlice_nonneg (fun y hy => quarticArcKernel_nonneg p hy) (quarticArcKernel_antitone hp₀.le) hθ))
  have hAll : G.nonincidentCurrent r ≤ C * ∑ j ∈ E, f j := by
    have hC : 0 ≤ C := div_nonneg (sq_nonneg D) (Real.rpow_nonneg hD.le _)
    refine hWeightedBound.trans (mul_le_mul_of_nonneg_left ?_ hC)
    have hAA : (∑ i ∈ A, m i * ∫ v in (0 : ℝ)..L, crossSlice K (t i) v) = ∑ j ∈ A, f j :=
      sum_congr rfl (fun i hi => by dsimp only [f]; rw [hEqA i hi])
    have hBB : (∑ i ∈ B, m i * ∫ v in (0 : ℝ)..L, crossSlice K (s i) v) = ∑ j ∈ B, f j :=
      sum_congr rfl (fun i hi => by dsimp only [f]; rw [hEqB i hi])
    rw [hAA, hBB, ← sum_union hAd]
    exact sum_le_sum_of_subset_of_nonneg hSubset (fun i hi _ => hf i hi)
  have hTerm (j : Fin n) (hj : j ∈ E) :
      (2 * C) * f j = G.currentMasses j / G.currentChord r j ^ p * quarticCrossBound p (G.shorterHalfAngle r j) := by
    let θ := G.shorterHalfAngle r j
    have hθ := G.shorterHalfAngle_range (mem_erase.mp hj).1
    have hSin := Real.sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans_lt (by linarith only [Real.pi_pos]))
    have hSlice := quarticArcKernel_slice_eq hp₀ hθ.1 hθ.2
    change 2 * (∫ v in (0 : ℝ)..L, crossSlice K θ v) =
      Real.sin θ ^ (-p) * quarticCrossBound p θ at hSlice
    change 2 * C * (m j * ∫ v in (0 : ℝ)..L, crossSlice K θ v) = _
    rw [show ∀ I : ℝ, 2 * C * (m j * I) = (C * m j) * (2 * I) from fun I => by ring, hSlice,
      G.shorterHalfAngle_chord (mem_erase.mp hj).1, Real.mul_rpow hD.le hSin.le,
      Real.rpow_neg hSin.le]
    dsimp only [C, m]
    rw [Real.rpow_add hD, Real.rpow_one]
    field_simp [hD.ne', (Real.rpow_pos_of_pos hD p).ne', (Real.rpow_pos_of_pos hSin p).ne']
    ring
  have h := mul_le_mul_of_nonneg_left hAll (show (0 : ℝ) ≤ 2 by norm_num)
  rw [← mul_assoc, mul_sum, sum_congr rfl hTerm] at h
  exact h

end ACS12.Configuration

end QuarticPhysicalCross

section QuarticMinimumCurrent

namespace ACS12.Configuration

open Finset HighCurrent
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {p : ℝ} (F : Configuration n p)

theorem radialUnitSource_quartic_current_upper (hn : 2 ≤ n) (hp : 4 ≤ p)
    (o : Fin n) (hMax : ∀ j, F.mass j ≤ F.mass o) (r : Fin n)
    (hMin : ∀ j, (F.radialUnitSource hn o).currentMasses r ≤ (F.radialUnitSource hn o).currentMasses j)
    {e : ℝ} (hCorrectionIntegral : ∀ j ≠ r, quarticCrossBound p ((F.radialUnitSource hn o).shorterHalfAngle r j) ≤ e) :
    let G := F.radialUnitSource hn o
    let q := G.currentMasses r
    let x := 1 / (2 * G.radius) ^ 2
    2 * G.commonCurrent ≤ q * Real.sqrt ((2 * q) ^ (-(2 / p)) - x) + e := by
  let G := F.radialUnitSource hn o
  let q := G.currentMasses r
  have hp₀ : 0 < p := by linarith only [hp]
  have hRow : 2 * G.coefficient * G.radius ^ 2 = 1 := by
    rw [← G.radial_row (G.currentOrder r)]
    exact F.radialUnitSource_radial hn hp₀ o _
  have hInc := G.minimum_incident_radius_upper hp₀ r hMin hRow
  have hCross := F.radialUnitSource_quartic_crossing hn hp o hMax r
  have hSum : (∑ j ∈ univ.erase r, G.currentMasses j / G.currentChord r j ^ p) = 1 := by
    rw [← hRow, ← G.currentReweighted_radial r]
    exact sum_congr rfl (fun j hj => (G.currentReweighted_row_identity (mem_erase.mp hj).1).symm)
  have hPoint :
      (∑ j ∈ univ.erase r, G.currentMasses j / G.currentChord r j ^ p * quarticCrossBound p (G.shorterHalfAngle r j)) ≤
        ∑ j ∈ univ.erase r, G.currentMasses j / G.currentChord r j ^ p * e :=
    sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (hCorrectionIntegral j (mem_erase.mp hj).1)
      (div_nonneg (G.mass_pos _).le (Real.rpow_nonneg (G.currentChord_pos (mem_erase.mp hj).1).le _)))
  rw [← sum_mul, hSum, one_mul] at hPoint
  change 2 * G.commonCurrent ≤ q * Real.sqrt ((2 * q) ^ (-(2 / p)) - 1 / (2 * G.radius) ^ 2) + e
  rw [G.commonCurrent_node_decomposition r]
  linarith only [hInc, hCross, hPoint]

theorem radialUnitSource_quartic_ratio_current_upper (hn : 2 ≤ n) (hp : 4 ≤ p)
    (o : Fin n) (hMax : ∀ j, F.mass j ≤ F.mass o) (r : Fin n)
    (hMin : ∀ j, (F.radialUnitSource hn o).currentMasses r ≤ (F.radialUnitSource hn o).currentMasses j)
    (hqSmall : (F.radialUnitSource hn o).currentMasses r ≤ 1 / 5) :
    2 * (F.radialUnitSource hn o).commonCurrent < 629 / 2000 := by
  let G := F.radialUnitSource hn o
  let q := G.currentMasses r
  let x := 1 / (2 * G.radius) ^ 2
  let A := (2 * q) ^ (-(1 / p))
  have hq : 0 < q := G.mass_pos _
  have hA : 0 < A := Real.rpow_pos_of_pos (mul_pos zero_lt_two hq) _
  have hUpper := F.radialUnitSource_quartic_current_upper hn hp o hMax r hMin (e := 1 / 16)
    (fun j hj => by
      change quarticCrossBound p (G.shorterHalfAngle r j) ≤ 1 / 16
      exact quarticCrossBound_le hp (G.shorterHalfAngle_range hj).1)
  have hA₂ : (2 * q) ^ (-(2 / p)) = A ^ 2 := by
    unfold A
    rw [← Real.rpow_mul_natCast (mul_pos zero_lt_two hq).le]
    congr 1
    norm_num
    ring
  have hAupper : Real.sqrt ((2 * q) ^ (-(2 / p)) - x) ≤ A := by
    rw [hA₂]
    have hx : 0 ≤ x := one_div_nonneg.mpr (sq_nonneg (2 * G.radius))
    exact (Real.sqrt_le_sqrt (sub_le_self (A ^ 2) hx)).trans_eq (Real.sqrt_sq hA.le)
  have hComparisonBound := minimumIncidentBound_exponent_le_four hp hq (show q ≤ 1 / 2 by linarith only [hqSmall])
  have hComparisonBound' := hComparisonBound.trans (minimumIncidentBound_mass_mono (p := 4) (Q := 1 / 5)
    (by norm_num) hq hqSmall)
  have hExact := minimumIncidentBound_four_power (q := 1 / 5) (by norm_num)
  have hPositive := minimumIncidentBound_pos (p := 4) (q := 1 / 5) (by norm_num)
  have hLt : (minimumIncidentBound 4 (1 / 5)) ^ 4 < (63 / 500 : ℝ) ^ 4 := by
    rw [hExact]
    norm_num
  have hInc := hComparisonBound'.trans_lt ((pow_lt_pow_iff_left₀ hPositive.le (by norm_num)
    (by decide : (4 : ℕ) ≠ 0)).mp hLt)
  change (q / 2) * A < 63 / 500 at hInc
  change 2 * G.commonCurrent ≤ q * Real.sqrt ((2 * q) ^ (-(2 / p)) - x) + 1 / 16 at hUpper
  linarith only [hInc, hUpper, mul_le_mul_of_nonneg_left hAupper hq.le]

end ACS12.Configuration

end QuarticMinimumCurrent

section QuarticPhysicalHump

namespace ACS12.Configuration

open Finset HighCurrent
set_option backward.isDefEq.respectTransparency false

theorem radialUnitSource_quartic_hump {n : ℕ} {p : ℝ} (F : Configuration n p)
    (hn : 2 ≤ n) (hp : 4 ≤ p) (o : Fin n) (hMax : ∀ i, F.mass i ≤ F.mass o)
    {B : ℝ} (hB : 1 / (2 * (F.radialUnitSource hn o).radius) ^ 2 < B) :
    let G := F.radialUnitSource hn o
    let r := G.currentOrder.symm o
    let x := 1 / (2 * G.radius) ^ 2
    (∑ j ∈ univ.erase r, G.currentReweightedMass r j * quarticHump x B (G.currentZeta r j)) ≤
      2 * ((B - x) ^ 2 / (4 * B) + (2 / 3) * Real.sqrt B - Real.sqrt x + x * Real.sqrt x / (3 * B)) := by
  let G := F.radialUnitSource hn o
  let r := G.currentOrder.symm o
  let D := 2 * G.radius
  let x := 1 / D ^ 2
  let L := Real.pi * D / 2
  let S := (univ : Finset (Fin n)).erase r
  let ν := G.currentReweightedMass r
  let f (z : ℝ) := quarticHump x B z
  have hD : 0 < D := mul_pos zero_lt_two G.radius_pos
  have hx : 0 < x := one_div_pos.mpr (sq_pos_of_pos hD)
  have hB₀ := hx.trans hB
  have hp₀ : 0 < p := by linarith only [hp]
  have hp₁ : 1 ≤ p := by linarith only [hp]
  have hDiam : 1 ≤ D := F.radialUnitSource_diameter_ge_one hn hp₀ o
  have hL : 1 ≤ L := by
    have h := mul_le_mul_of_nonneg_left hDiam Real.pi_pos.le
    dsimp only [L]
    linarith only [h, ACS12.pi_lower]
  have hRoot (j : Fin n) (hj : j ∈ S) : 1 ≤ G.currentChord r j := by
    have hjr : G.currentOrder j ≠ o := by
      intro h
      apply (mem_erase.mp hj).1
      exact G.currentOrder.injective (by simpa only [r, Equiv.apply_symm_apply] using h)
    simpa only [currentChord, r, Equiv.apply_symm_apply] using
      F.radialUnitSource_root_chord hn hp₀ o (G.currentOrder j) hjr
  have hWeight (j : Fin n) (hj : j ∈ S) : ν j ≤ G.currentMasses j :=
    reweightedMass_le hp (G.mass_pos _).le (hRoot j hj)
  have hw (j : Fin n) (hj : j ∈ S) : 0 ≤ ν j ∧ ν j ≤ 1 :=
    ⟨reweightedMass_nonneg (G.mass_pos _).le (norm_nonneg _),
      (hWeight j hj).trans (F.radialUnitSource_maximum hn o hMax (G.currentOrder j))⟩
  have hPack {i j : Fin n} (hi : i ∈ S) (hij : i ≠ j) :
      ν i ≤ ‖G.position (G.currentOrder i) - G.position (G.currentOrder j)‖ :=
    (hWeight i hi).trans (F.radialUnitSource_mass_le_chord hn hp₁ o hMax _ _
      (G.currentOrder.injective.ne hij))
  have hHalf (t : Fin n → ℝ) (T : Finset (Fin n)) (hT : T ⊆ S)
      (hDom : ∀ j ∈ T, t j ∈ Set.Icc 1 L)
      (hSep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ν i ≤ |t i - t j|)
      (hEq : ∀ j ∈ T, G.currentZeta r j = circleCurrentZeta D (t j)) :
      (∑ j ∈ T, ν j * f (G.currentZeta r j)) ≤
        (B - x) ^ 2 / (4 * B) + (2 / 3) * Real.sqrt B - Real.sqrt x + x * Real.sqrt x / (3 * B) := by
    let z := circleCurrentZeta D
    have hC : ContinuousOn z (Set.Icc 1 L) := circleCurrentZeta_continuousOn hD (by norm_num)
    have hAnti : AntitoneOn z (Set.Icc 1 L) := circleCurrentZeta_antitone hD (by norm_num)
    have hz (y : ℝ) (hy : y ∈ Set.Icc 1 L) : 0 ≤ z y :=
      circleCurrentZeta_nonneg hD (zero_lt_one.trans_le hy.1) hy.2
    have hCap := finite_unimodal_capacity t ν T hL (by positivity : 0 ≤ (B-x)^2/(4*B))
      ((quarticHump_continuous x B).comp_continuousOn hC)
      (fun y _ => quarticHump_nonneg x B (z y))
      (fun y _ => quarticHump_height hB₀ (z y))
      (fun {u v w} hu hw' huv hvw => by
        let hv : v ∈ Set.Icc 1 L := ⟨hu.1.trans huv, hvw.trans hw'.2⟩
        simp only [Function.comp_apply]
        rw [min_comm]
        exact quarticHump_min hB₀ (hz w hw') (hAnti hv hw' hvw) (hAnti hu hv huv))
      (fun j hj => hw j (hT hj)) hDom hSep
    have hInt := quarticHump_arc_integral hx hB hL hC
      (fun y hy => circleCurrentZeta_deriv hD (zero_lt_one.trans_le hy.1) hy.2)
      (hz 1 ⟨le_rfl, hL⟩) (circleCurrentZeta_end hD)
    simp only [Function.comp_apply] at hCap
    rw [sum_congr rfl (fun j hj => by rw [hEq j hj])]
    unfold f
    linarith only [hCap, hInt]
  let front := S.filter (fun j => halfArc G.currentAngles r j ≤ Real.pi / 2)
  let back := S.filter (fun j => ¬halfArc G.currentAngles r j ≤ Real.pi / 2)
  have hFront := hHalf (G.currentForwardArc r) front (fun _ hj => (mem_filter.mp hj).1)
    (fun j hj => G.currentForwardArc_half_bounds (mem_erase.mp (mem_filter.mp hj).1).1
      (hRoot j (mem_filter.mp hj).1) (mem_filter.mp hj).2)
    (fun i hi j hj hij => (hPack (mem_filter.mp hi).1 hij).trans (G.currentForwardArc_pair_chord r i j))
    (fun j hj => G.currentZeta_forward (mem_erase.mp (mem_filter.mp hj).1).1 (mem_filter.mp hj).2)
  have hBack := hHalf (G.currentBackwardArc r) back (fun _ hj => (mem_filter.mp hj).1)
    (fun j hj => G.currentBackwardArc_half_bounds (mem_erase.mp (mem_filter.mp hj).1).1
      (hRoot j (mem_filter.mp hj).1) (le_of_not_ge (mem_filter.mp hj).2))
    (fun i hi j hj hij => (hPack (mem_filter.mp hi).1 hij).trans (G.currentBackwardArc_pair_chord r i j))
    (fun j hj => G.currentZeta_backward (mem_erase.mp (mem_filter.mp hj).1).1 (le_of_not_ge (mem_filter.mp hj).2))
  have hPartition : (∑ j ∈ front, ν j * f (G.currentZeta r j)) +
      (∑ j ∈ back, ν j * f (G.currentZeta r j)) = ∑ j ∈ S, ν j * f (G.currentZeta r j) :=
    sum_filter_add_sum_filter_not S _ _
  change (∑ j ∈ S, ν j * f (G.currentZeta r j)) ≤ _
  linarith only [hFront, hBack, hPartition]

end ACS12.Configuration

end QuarticPhysicalHump

section QuarticRatioScalar

namespace ACS12.HighCurrent

theorem quarticRatio_hump_scalar {x β D H : ℝ} (hx : 0 ≤ x) (hβ : x < β)
    (hId : D * (β + x) = H)
    (hD : D ≤ (3 * β - x) ^ 2 / (4 * β) +
      2 * Real.sqrt (3 * β) - 3 * Real.sqrt x + x * Real.sqrt x / (3 * β)) :
    H ≤ 3 * β ^ 2 + 4 * β * Real.sqrt β := by
  have hβ₀ : 0 < β := hx.trans_lt hβ
  have hAdd : 0 ≤ β + x := by positivity
  have hP : 0 ≤ 3 * β - x := by linarith only [hβ₀, hβ]
  have hPeak : (β + x) * ((3 * β - x) ^ 2 / (4 * β)) ≤ 3 * β ^ 2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 4 * β)]
    have h₁ : (β + x) * (3 * β - x) ≤ 4 * β ^ 2 := by nlinarith only [sq_nonneg (β - x)]
    have h₂ := mul_le_mul_of_nonneg_right h₁ hP
    have h₃ := mul_le_mul_of_nonneg_left (show 3 * β - x ≤ 3 * β by linarith only [hx])
      (show 0 ≤ 4 * β ^ 2 by positivity)
    linarith only [h₂, h₃]
  have hU : x * Real.sqrt x / (3 * β) ≤ Real.sqrt x / 3 := by
    apply (div_le_iff₀ (by positivity : 0 < 3 * β)).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hβ.le) (Real.sqrt_nonneg x)]
  have hB : Real.sqrt (3 * β) = Real.sqrt 3 * Real.sqrt β := Real.sqrt_mul (by norm_num) _
  have hS : Real.sqrt 3 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hAM : 2 * Real.sqrt β * Real.sqrt x ≤ β + x := by
    nlinarith only [sq_nonneg (Real.sqrt β - Real.sqrt x), Real.sq_sqrt hx, Real.sq_sqrt hβ₀.le]
  have hLoss : 2 * x * Real.sqrt (3 * β) ≤ (β + x) * ((8 / 3) * Real.sqrt x) := by
    have h₁ := mul_le_mul_of_nonneg_right hAM (show 0 ≤ (8 / 3) * Real.sqrt x by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hS (show 0 ≤ 2 * x * Real.sqrt β by positivity)
    have h₃ : 0 ≤ x * Real.sqrt β := by positivity
    rw [hB]
    nlinarith only [h₁, h₂, h₃, congrArg ((16 / 3) * Real.sqrt β * ·) (Real.sq_sqrt hx)]
  have hGain := mul_le_mul_of_nonneg_right hS (show 0 ≤ 2 * β * Real.sqrt β by positivity)
  have hTail : (β + x) * (2 * Real.sqrt (3 * β) - 3 * Real.sqrt x + x * Real.sqrt x / (3 * β)) ≤
      4 * β * Real.sqrt β := by
    have h₁ := mul_le_mul_of_nonneg_left hU hAdd
    rw [hB] at hLoss
    rw [hB]
    linarith only [h₁, hLoss, hGain]
  have h := mul_le_mul_of_nonneg_left hD hAdd
  rw [mul_comm (β + x) D, hId] at h
  linarith only [h, hPeak, hTail]

end ACS12.HighCurrent

end QuarticRatioScalar

section QuarticStartMargin

namespace ACS12.HighCurrent

open Set

noncomputable def quarticStartEtaLimit : ℝ := Real.sqrt (3 / 14)

noncomputable def quarticStartMargin (A b t : ℝ) : ℝ :=
  (11 / 13) * (1 - t ^ 2) ^ (5 / 4 : ℝ) -
    (3 / 4) * A * Real.sqrt (1 - b * t) - 1 / 16

private theorem eta_limit_pos : 0 < quarticStartEtaLimit := Real.sqrt_pos.mpr (by norm_num)

private theorem eta_limit_lt_half : quarticStartEtaLimit < 1 / 2 := by
  unfold quarticStartEtaLimit
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private theorem quarter_shift {x : ℝ} (hx : 0 < x) :
    x ^ (1 / 4 : ℝ) = x * x ^ (-3 / 4 : ℝ) := by
  calc
    _ = x ^ ((1 : ℝ) + (-3 / 4 : ℝ)) := by norm_num
    _ = _ := by rw [Real.rpow_add hx, Real.rpow_one]

private theorem quarticStartMargin_concave {A b : ℝ} (hA : A ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    ConcaveOn ℝ (Icc 0 quarticStartEtaLimit) (quarticStartMargin A b) := by
  let f (t : ℝ) := 1 - t ^ 2
  let g (t : ℝ) := 1 - b * t
  let D (t : ℝ) := -(55 / 26) * f t ^ (1 / 4 : ℝ) * t + (3 / 8) * A * b * g t ^ (-1 / 2 : ℝ)
  let DD (t : ℝ) := -(55 / 26) * f t ^ (-3 / 4 : ℝ) * (1 - (3 / 2) * t ^ 2) +
    (3 / 16) * A * b ^ 2 * g t ^ (-3 / 2 : ℝ)
  have ht (t : ℝ) (hh : t ∈ Icc 0 quarticStartEtaLimit) : t ≤ 1 / 2 := hh.2.trans eta_limit_lt_half.le
  have hts (t : ℝ) (hh : t ∈ Icc 0 quarticStartEtaLimit) : t ^ 2 ≤ 1 / 4 := by
    have hh' := pow_le_pow_left₀ hh.1 (ht t hh) 2
    norm_num at hh'
    exact hh'
  have hf₀ (t : ℝ) (hh : t ∈ Icc 0 quarticStartEtaLimit) : 0 < f t := by
    dsimp only [f]
    linarith only [hts t hh]
  have hg₁ (t : ℝ) (hh : t ∈ Icc 0 quarticStartEtaLimit) : 1 / 2 ≤ g t := by
    dsimp only [g]
    linarith only [mul_le_of_le_one_left hh.1 hb.2, ht t hh]
  have hg₀ (t : ℝ) (hh : t ∈ Icc 0 quarticStartEtaLimit) : 0 < g t :=
    (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hg₁ t hh)
  have hf (t : ℝ) : HasDerivAt f (-2 * t) t := by
    unfold f
    convert (hasDerivAt_pow 2 t).const_sub 1 using 1
    norm_num
  have hg (t : ℝ) : HasDerivAt g (-b) t := by
    unfold g
    simpa only [mul_one, id_eq] using ((hasDerivAt_id t).const_mul b).const_sub 1
  have hD (t : ℝ) (hh : t ∈ Icc 0 quarticStartEtaLimit) :
      HasDerivAt (quarticStartMargin A b) (D t) t := by
    have hF := (hf t).rpow_const (p := 5 / 4) (Or.inl (hf₀ t hh).ne')
    have hG := (hg t).rpow_const (p := 1 / 2) (Or.inl (hg₀ t hh).ne')
    unfold D quarticStartMargin
    convert (((hF.const_mul (11 / 13)).sub (hG.const_mul ((3 / 4) * A))).sub_const (1 / 16)) using 1
    · funext y
      simp only [Pi.sub_apply, f, g, Real.sqrt_eq_rpow]
    · rw [show (5 / 4 : ℝ) - 1 = 1 / 4 by norm_num,
        show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num]
      ring
  have hDD (t : ℝ) (hh : t ∈ Icc 0 quarticStartEtaLimit) : HasDerivAt D (DD t) t := by
    have hF := (hf t).rpow_const (p := 1 / 4) (Or.inl (hf₀ t hh).ne')
    have hG := (hg t).rpow_const (p := -1 / 2) (Or.inl (hg₀ t hh).ne')
    unfold D DD
    convert (((hF.mul (hasDerivAt_id t)).const_mul (-(55 / 26))).add
      (hG.const_mul ((3 / 8) * A * b))) using 1
    · funext y
      simp only [Pi.add_apply, Pi.mul_apply, id_eq]
      ring
    · simp only [id_eq]
      rw [show (1 / 4 : ℝ) - 1 = -3 / 4 by norm_num,
        show (-1 / 2 : ℝ) - 1 = -3 / 2 by norm_num, quarter_shift (hf₀ t hh)]
      dsimp only [f]
      ring
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _) (f' := D) (f'' := DD)
  · exact fun t hh => (hD t hh).continuousAt.continuousWithinAt
  · exact fun t hh => (hD t (interior_subset hh)).hasDerivWithinAt
  · exact fun t hh => (hDD t (interior_subset hh)).hasDerivWithinAt
  · intro t hh
    have hh' := interior_subset hh
    have hF : 1 ≤ f t ^ (-3 / 4 : ℝ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hf₀ t hh') (sub_le_self _ (sq_nonneg t)) (by norm_num)
    have hF' : 5 / 8 ≤ 1 - (3 / 2) * t ^ 2 := by linarith only [hts t hh']
    have hLeft := mul_le_mul hF hF' (by norm_num : (0 : ℝ) ≤ 5 / 8) (zero_le_one.trans hF)
    have hG : g t ^ (-3 / 2 : ℝ) ≤ 4 := by
      have h1 : g t ≤ 1 := sub_le_self _ (mul_nonneg hb.1 hh'.1)
      have h := Real.rpow_le_rpow_of_exponent_ge (hg₀ t hh') h1
        (show (-2 : ℝ) ≤ -3 / 2 by norm_num)
      rw [Real.rpow_neg (hg₀ t hh').le, Real.rpow_two] at h
      have hSq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (hg₁ t hh') 2
      exact h.trans (by
        norm_num at hSq
        have hi := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) hSq
        norm_num at hi
        exact hi)
    have hb₂ : b ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hb.1 hb.2 2
    have hAb : A * b ^ 2 ≤ 1 := by
      simpa using mul_le_mul hA.2 hb₂ (sq_nonneg b) (show (0 : ℝ) ≤ 1 by norm_num)
    have hRight := mul_le_mul hAb hG (Real.rpow_nonneg (hg₀ t hh').le _) (show (0 : ℝ) ≤ 1 by norm_num)
    dsimp only [DD]
    linarith only [hLeft, hRight]

private theorem quarticStart_left_limit :
    (5 / 8 : ℝ) < (11 / 13) * (1 - quarticStartEtaLimit ^ 2) ^ (5 / 4 : ℝ) := by
  have ht : quarticStartEtaLimit ^ 2 = 3 / 14 := Real.sq_sqrt (by norm_num)
  rw [ht]
  have hBase : 0 < 1 - (3 / 14 : ℝ) := by norm_num
  apply (pow_lt_pow_iff_left₀ (by norm_num) (by positivity) (by decide : (4 : ℕ) ≠ 0)).mp
  rw [mul_pow, ← Real.rpow_mul_natCast hBase.le,
    show (5 / 4 : ℝ) * (4 : ℕ) = (5 : ℕ) by norm_num, Real.rpow_natCast]
  norm_num

private theorem quarticStart_right_limit {r : ℝ} (hr : r ∈ Icc 0 1) :
    (3 / 4 : ℝ) * (2 / 3 : ℝ) ^ (r / 4) *
      Real.sqrt (1 - (2 : ℝ) ^ (-(r / 2)) * quarticStartEtaLimit) + 1 / 16 < 5 / 8 := by
  let A := (2 / 3 : ℝ) ^ (r / 4)
  let b := (2 : ℝ) ^ (-(r / 2))
  have hA : 0 < A := Real.rpow_pos_of_pos (by norm_num) _
  have hb : 0 < b := Real.rpow_pos_of_pos (by norm_num) _
  have hb₁ : b ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith only [hr.1])
  have h η : 0 ≤ η → η ≤ 1 / 2 → 0 ≤ 1 - b * η := by
    intro hη hη₁
    linarith only [mul_le_of_le_one_left hη hb₁, hη₁]
  have hT := h quarticStartEtaLimit eta_limit_pos.le eta_limit_lt_half.le
  have hBase : (2 / 3 : ℝ) ≤ (1 / 2 : ℝ) ^ (4 / 7 : ℝ) := by
    apply (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by decide : (7 : ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 1 / 2),
      show (4 / 7 : ℝ) * (7 : ℕ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  have hAB : A ^ 2 ≤ b ^ (4 / 7 : ℝ) := by
    have hc := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 2 / 3) hBase
      (show 0 ≤ r / 2 by linarith only [hr.1])
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hc
    unfold A b
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2 / 3),
      Real.rpow_neg_eq_inv_rpow, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    convert hc using 2 <;> push_cast <;> ring
  have hAM : b ^ (4 / 7 : ℝ) ≤ (3 + 4 * b) / 7 := by
    have hB := rpow_one_add_le_one_add_mul_self (s := b - 1) (p := 4 / 7)
      (by linarith only [hb]) (by norm_num) (by norm_num)
    rw [show 1 + (b - 1) = b by ring] at hB
    linarith only [hB]
  have hEta : (23 / 50 : ℝ) < quarticStartEtaLimit := by
    unfold quarticStartEtaLimit
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 23 / 50)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hT' : 1 - b * quarticStartEtaLimit ≤ 1 - (23 / 50) * b := by
    nlinarith only [mul_le_mul_of_nonneg_left hEta.le hb.le]
  have hMul : A ^ 2 * (1 - b * quarticStartEtaLimit) < 9 / 16 := by
    apply lt_of_le_of_lt (mul_le_mul (hAB.trans hAM) hT' hT (by positivity))
    nlinarith only [sq_nonneg (b - 131 / 184)]
  have hRoot : A * Real.sqrt (1 - b * quarticStartEtaLimit) < 3 / 4 := by
    apply (pow_lt_pow_iff_left₀ (by positivity) (by norm_num) (by decide : (2 : ℕ) ≠ 0)).mp
    rw [mul_pow, Real.sq_sqrt hT]
    norm_num at hMul ⊢
    exact hMul
  change (3 / 4) * A * Real.sqrt (1 - b * quarticStartEtaLimit) + 1 / 16 < 5 / 8
  linarith only [hRoot]

theorem quarticStart_margin_pos {r t : ℝ} (hr : r ∈ Icc 0 1) (ht : t ∈ Icc 0 quarticStartEtaLimit) :
    0 < quarticStartMargin ((2 / 3 : ℝ) ^ (r / 4)) ((2 : ℝ) ^ (-(r / 2))) t := by
  let A := (2 / 3 : ℝ) ^ (r / 4)
  let b := (2 : ℝ) ^ (-(r / 2))
  have hA : A ∈ Icc 0 1 :=
    ⟨by positivity, Real.rpow_le_one (by norm_num) (by norm_num) (by linarith only [hr.1])⟩
  have hb : b ∈ Icc 0 1 :=
    ⟨by positivity, Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith only [hr.1])⟩
  have hC := quarticStartMargin_concave hA hb
  have h0 : 0 < quarticStartMargin A b 0 := by
    norm_num [quarticStartMargin]
    linarith only [hA.2]
  have h1 : 0 < quarticStartMargin A b quarticStartEtaLimit := by
    unfold quarticStartMargin
    have hR := quarticStart_right_limit hr
    change (3 / 4) * A * Real.sqrt (1 - b * quarticStartEtaLimit) + 1 / 16 < 5 / 8 at hR
    linarith only [quarticStart_left_limit, hR]
  let s := t / quarticStartEtaLimit
  have hs : 0 ≤ s := div_nonneg ht.1 eta_limit_pos.le
  have hs₁ : s ≤ 1 := (div_le_one eta_limit_pos).mpr ht.2
  have h := hC.2 (show (0 : ℝ) ∈ Icc 0 quarticStartEtaLimit from ⟨le_rfl, eta_limit_pos.le⟩)
    (show quarticStartEtaLimit ∈ Icc 0 quarticStartEtaLimit from ⟨eta_limit_pos.le, le_rfl⟩)
    (sub_nonneg.mpr hs₁) hs (by ring : 1 - s + s = 1)
  simp only [smul_eq_mul, mul_zero, zero_add] at h
  rw [show s * quarticStartEtaLimit = t by dsimp only [s]; field_simp [eta_limit_pos.ne']] at h
  change 0 < quarticStartMargin A b t
  by_cases hS : 0 < s
  · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs₁) h0.le)
      (mul_pos hS h1)).trans_le h
  · have hS₀ : s = 0 := le_antisymm (le_of_not_gt hS) hs
    rw [hS₀, sub_zero, one_mul, zero_mul, add_zero] at h
    exact h0.trans_le h

end ACS12.HighCurrent

end QuarticStartMargin

section QuarticStartCountMotion

namespace ACS12.HighCurrent

open Set

theorem quarticStart_count_contradiction {r z k q J : ℝ}
    (hr : r ∈ Icc 0 1) (hz : z ∈ Icc 0 (9 / 25))
    (hk : k ∈ Icc 0 (64 / 169)) (hq : 0 < q) (hqU : q ≤ 3 / 4)
    (hCorr : (q / (3 / 4)) ^ r * k ≤ (2 : ℝ) ^ r * z ^ 2)
    (hEta : (2 : ℝ) ^ r * z ^ 2 ≤ 3 / 14)
    (hLo : quarticCountConstant * (1 - k) ^ (5 / 4 : ℝ) ≤ J)
    (hHi : J ≤ q * (2 * q) ^ (-(r / 4)) * Real.sqrt (1 - z) + 1 / 16) : False := by
  let η := (2 : ℝ) ^ (r / 2) * z
  have hη₀ : 0 ≤ η := mul_nonneg (Real.rpow_nonneg (by norm_num) _) hz.1
  have hηSq : η ^ 2 = (2 : ℝ) ^ r * z ^ 2 := by
    unfold η
    rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    congr 2
    push_cast
    ring
  have hη : η ∈ Icc 0 quarticStartEtaLimit := by
    refine ⟨hη₀, ?_⟩
    apply (pow_le_pow_iff_left₀ hη₀ (Real.sqrt_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp
    change η ^ 2 ≤ (Real.sqrt (3 / 14)) ^ 2
    rw [hηSq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 14)]
    exact hEta
  have hZ : (2 : ℝ) ^ (-(r / 2)) * η = z := by
    unfold η
    rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel,
      Real.rpow_zero, one_mul]
  have hLoss := quarticCount_lower_loss hr hEta hk hq hqU hCorr
  rw [← hηSq] at hLoss
  have hGain := quarticCount_incident_gain hr hq hqU hz
  have hGap : 0 ≤ 3 / 4 - q := sub_nonneg.mpr hqU
  have hBound : quarticCountConstant * (1 - η ^ 2) ^ (5 / 4 : ℝ) ≤
      (3 / 4) * (2 / 3 : ℝ) ^ (r / 4) * Real.sqrt (1 - z) + 1 / 16 := by
    linarith only [hLoss, hGain, hLo, hHi, hGap]
  have hPow : 0 ≤ (1 - η ^ 2) ^ (5 / 4 : ℝ) := by
    rw [hηSq]
    exact Real.rpow_nonneg (by linarith only [hEta]) _
  have hC : (11 / 13 : ℝ) ≤ quarticCountConstant :=
    quarticCountConstant_lower.le
  have h' := quarticStart_margin_pos hr hη
  unfold quarticStartMargin at h'
  rw [hZ] at h'
  linarith only [h', hBound, mul_le_mul_of_nonneg_right hC hPow]

end ACS12.HighCurrent

end QuarticStartCountMotion

section QuarticStartCount

namespace ACS12.Configuration

open Finset HighCurrent Pressure
set_option backward.isDefEq.respectTransparency false

private theorem quartic_count_reweighted_radius {p U x W : ℝ}
    (hp : 0 < p) (hU : 1 ≤ U) (hU3 : U ≤ 3) (hx : 0 ≤ x)
    (hW : W ≤ U ^ (4 / p))
    (hRow : 2 * x ≤ (U + 1) / (1 + 3 * U / 4) ^ (1 + 2 / p)) :
    x ^ 2 * W ≤ 64 / 169 := by
  let T := 1 + 3 * U / 4
  have hU0 : 0 < U := by linarith
  have hT : 0 < T := by unfold T; positivity
  have hUT : U ≤ T := by unfold T; linarith
  have hPow := Real.rpow_le_rpow hU0.le hUT (show 0 ≤ 2 / p by positivity)
  have hX : x * T ^ (2 / p) ≤ 8 / 13 := by
    have hWeightedBound := (le_div_iff₀ (Real.rpow_pos_of_pos hT (1 + 2 / p))).mp hRow
    change 2 * x * T ^ (1 + 2 / p) ≤ U + 1 at hWeightedBound
    rw [Real.rpow_add hT, Real.rpow_one] at hWeightedBound
    apply (mul_le_mul_iff_left₀ (show 0 < 2 * T by positivity)).mp
    calc
      x * T ^ (2 / p) * (2 * T) = 2 * x * (T * T ^ (2 / p)) := by ring
      _ ≤ U + 1 := hWeightedBound
      _ ≤ (8 / 13) * (2 * T) := by unfold T; linarith
  have hXU := (mul_le_mul_of_nonneg_left hPow hx).trans hX
  have hSq := pow_le_pow_left₀ (show 0 ≤ x * U ^ (2 / p) by positivity) hXU 2
  rw [mul_pow, ← Real.rpow_mul_natCast hU0.le,
    show (2 / p) * (2 : ℕ) = 4 / p by push_cast; ring] at hSq
  exact (mul_le_mul_of_nonneg_left hW (sq_nonneg x)).trans
    (by norm_num at hSq ⊢; exact hSq)

private theorem quarticStart_current_upper {n : ℕ} {p : ℝ} (F : Configuration n p)
    (hn : 2 ≤ n) (hp : 4 ≤ p) (o : Fin n) (hMax : ∀ j, F.mass j ≤ F.mass o) (r : Fin n)
    (hMin : ∀ j, (F.radialUnitSource hn o).currentMasses r ≤ (F.radialUnitSource hn o).currentMasses j) :
    let G := F.radialUnitSource hn o
    let q := G.currentMasses r
    let z := (1 / (2 * G.radius) ^ 2) * (2 * q) ^ (2 / p)
    2 * G.commonCurrent ≤ q * (2 * q) ^ (-(1 / p)) * Real.sqrt (1 - z) + 1 / 16 := by
  let G := F.radialUnitSource hn o
  let q := G.currentMasses r
  let x := 1 / (2 * G.radius) ^ 2
  let z := x * (2 * q) ^ (2 / p)
  let a := (2 * q) ^ (-(1 / p))
  have hx : 0 < x := one_div_pos.mpr (sq_pos_of_pos (mul_pos zero_lt_two G.radius_pos))
  have hq : 0 < q := G.mass_pos _
  have hq2 : 0 < 2 * q := mul_pos zero_lt_two hq
  have ha : 0 < a := Real.rpow_pos_of_pos hq2 _
  have hCorrectionIntegral (j : Fin n) (hj : j ≠ r) :
      quarticCrossBound p (G.shorterHalfAngle r j) ≤ 1 / 16 := by
    exact quarticCrossBound_le hp (G.shorterHalfAngle_range hj).1
  have hUpper := F.radialUnitSource_quartic_current_upper hn hp o hMax r hMin hCorrectionIntegral
  change 2 * G.commonCurrent ≤ q * Real.sqrt ((2 * q) ^ (-(2 / p)) - x) + 1 / 16 at hUpper
  have hLift : (2 * q) ^ (-(2 / p)) = a ^ 2 := by
    dsimp only [a]
    rw [← Real.rpow_mul_natCast hq2.le]
    congr 1
    push_cast
    ring
  have hInv : (2 * q) ^ (-(2 / p)) * (2 * q) ^ (2 / p) = 1 := by
    rw [← Real.rpow_add hq2, neg_add_cancel, Real.rpow_zero]
  have hTermBound : (2 * q) ^ (-(2 / p)) - x = a ^ 2 * (1 - z) := by
    rw [← hLift]
    dsimp only [z]
    have hxEq := congrArg (x * ·) hInv
    linarith only [hxEq]
  rw [hTermBound, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le] at hUpper
  change 2 * G.commonCurrent ≤ q * a * Real.sqrt (1 - z) + _
  linarith only [hUpper]

/-- With exponent at least four, the total mass strictly exceeds four times
the maximum label mass. The current bounds use one maximum and one minimum
of the original configuration. -/
theorem quarticStart_massTotal_div_mass_gt_four {n : ℕ} {p : ℝ} (F : Configuration n p)
    (hn : 5 ≤ n) (hp : 4 ≤ p) (o : Fin n) (hMax : ∀ j, F.mass j ≤ F.mass o) :
    4 < massTotal F.mass / F.mass o := by
  have hn₂ : 2 ≤ n := by omega
  have hp₀ : 0 < p := by linarith
  let G := F.radialUnitSource hn₂ o
  let M := massTotal G.mass
  let U := M - 1
  let x := 1 / (2 * G.radius) ^ 2
  let oRank := G.currentOrder.symm o
  let W := G.currentReweightedTotal oRank
  let k := x ^ 2 * W
  let r := 4 / p
  have hMOrig : M = massTotal F.mass / F.mass o := by
    dsimp [M, G, massTotal]
    simp_rw [F.radialUnitSource_mass]
    rw [← sum_div]
  rw [← hMOrig]
  by_contra! hM4
  have hM2 : 2 ≤ M := F.radialUnitSource_totalMass_ge_two hn₂ o
  have hU1 : 1 ≤ U := by unfold U; linarith
  have hU3 : U ≤ 3 := by unfold U; linarith
  have hU0 : 0 < U := by linarith
  have hx : 0 < x := one_div_pos.mpr (sq_pos_of_pos (mul_pos zero_lt_two G.radius_pos))
  have hRoot : G.mass o = 1 := F.radialUnitSource_root hn₂ o
  obtain ⟨i, _, hi⟩ := (univ : Finset (Fin n)).exists_min_image G.mass
    ⟨⟨0, by omega⟩, mem_univ _⟩
  let q := G.mass i
  let z := x * (2 * q) ^ (2 / p)
  let iRank := G.currentOrder.symm i
  have hMin (j : Fin n) : q ≤ G.mass j := hi j (mem_univ _)
  have hq : 0 < q := G.mass_pos i
  have hqU : q ≤ U / 4 := by
    have hSum := sum_le_sum (fun j (_ : j ∈ univ.erase o) => hMin j)
    rw [sum_const, nsmul_eq_mul, sum_erase_eq_sub (mem_univ o), hRoot] at hSum
    have hCard : (4 : ℝ) ≤ ((univ.erase o).card : ℝ) := by
      exact_mod_cast (show 4 ≤ (univ.erase o).card by simp; omega)
    have hScale := mul_le_mul_of_nonneg_right hCard hq.le
    change ((univ.erase o).card : ℝ) * q ≤ U at hSum
    linarith only [hSum, hScale]
  have hq₃₄ : q ≤ 3 / 4 := by linarith
  have hW : W ≤ U ^ (4 / p) := F.radialUnitSource_reweightedTotal_holder hn₂ hp o
  have hW0 : 0 ≤ W := sum_nonneg fun j hj => reweightedMass_nonneg (G.mass_pos _).le
    (G.currentChord_pos (mem_erase.mp hj).1).le
  have hRow : 2 * x ≤ (U + 1) / (1 + 3 * U / 4) ^ (1 + 2 / p) := by
    have h := F.radialUnitSource_row_moment_radius hn₂ hp₀ o i
    change 2 * x ≤ M / (M - q) ^ (1 + 2 / p) at h
    have hT0 : 0 < 1 + 3 * U / 4 := by positivity
    have hT : 1 + 3 * U / 4 ≤ M - q := by unfold U at hqU ⊢; linarith
    have hPow := Real.rpow_le_rpow hT0.le hT (show 0 ≤ 1 + 2 / p by positivity)
    rw [show U + 1 = M by unfold U; ring]
    exact h.trans (div_le_div_of_nonneg_left (show 0 ≤ M by linarith)
      (Real.rpow_pos_of_pos hT0 _) hPow)
  have hk₀ : 0 ≤ k := mul_nonneg (sq_nonneg x) hW0
  have hkU : k ≤ 64 / 169 := quartic_count_reweighted_radius hp₀ hU1 hU3 hx.le hW hRow
  have hr : r ∈ Set.Icc 0 1 := ⟨by unfold r; positivity, (div_le_one hp₀).mpr hp⟩
  have hLevel : 2 * G.coefficient * G.radius ^ 2 = 1 := by
    rw [← G.radial_row o]
    exact F.radialUnitSource_radial hn₂ hp₀ o o
  letI : NeZero n := ⟨by omega⟩
  have hzFive : z ≤ (5 - Real.sqrt 5) / 8 :=
    G.quartic_adjacent_radius_five hn hp₀ hq hMin hLevel
  have hzU : z ≤ 9 / 25 := hzFive.trans (by linarith only [sqrt_five_lower])
  have hz : z ∈ Set.Icc 0 (9 / 25) :=
    ⟨mul_nonneg hx.le (Real.rpow_nonneg (by positivity [hq]) _), hzU⟩
  have hqTwo : 0 < 2 * q := mul_pos zero_lt_two hq
  have hqRatio : 0 < q / (3 / 4) := div_pos hq (by norm_num)
  have hW3 : W ≤ (3 : ℝ) ^ r := hW.trans (Real.rpow_le_rpow hU0.le hU3 hr.1)
  have hzSq : z ^ 2 = x ^ 2 * (2 * q) ^ r := by
    unfold z r
    rw [mul_pow, ← Real.rpow_mul_natCast hqTwo.le]
    congr 2
    push_cast
    ring
  have hCorr : (q / (3 / 4)) ^ r * k ≤ (2 : ℝ) ^ r * z ^ 2 := by
    calc
      _ ≤ (q / (3 / 4)) ^ r * (x ^ 2 * (3 : ℝ) ^ r) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW3 (sq_nonneg x))
          (Real.rpow_nonneg hqRatio.le _)
      _ = x ^ 2 * ((q / (3 / 4)) ^ r * (3 : ℝ) ^ r) := by ring
      _ = x ^ 2 * (4 * q) ^ r := by
        rw [← Real.mul_rpow hqRatio.le (by norm_num : (0 : ℝ) ≤ 3)]
        congr 2
        ring
      _ = (2 : ℝ) ^ r * z ^ 2 := by
        rw [hzSq, mul_left_comm, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hqTwo.le]
        congr 2
        ring
  have hEtaEq : (2 : ℝ) ^ r * z ^ 2 = (4 * q) ^ (4 / p) / (2 * G.radius) ^ 4 := by
    rw [hzSq, mul_left_comm, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hqTwo.le]
    have hA : 0 < 2 * G.radius := mul_pos zero_lt_two G.radius_pos
    unfold r x
    rw [show 2 * (2 * q) = 4 * q by ring]
    field_simp [hA.ne']
  have hEta : (2 : ℝ) ^ r * z ^ 2 ≤ 3 / 14 :=
    hEtaEq.trans_le (G.quarticStart_eta_square hn hp hq hMin hLevel)
  have hH : 0 < 1 - k := by linarith
  obtain ⟨β, hβ, hId, hHarm, hJ⟩ := F.radialUnitSource_quartic_barycenter hn₂ hp o hH
  have hHarm' := hHarm.trans (mul_le_of_le_one_right (hx.trans hβ).le
    (show (massTotal G.mass - 2) / 2 ≤ 1 by change (M - 2) / 2 ≤ 1; linarith))
  have hLower := quarticBarycenter_count_lower hx.le hβ hH hId hHarm' hJ
  have hMass : G.currentMasses iRank = q := by
    simp only [currentMasses, Function.comp_apply, iRank, Equiv.apply_symm_apply, q]
  have hMinimum (j : Fin n) : G.currentMasses iRank ≤ G.currentMasses j := by
    rw [hMass]
    exact hMin _
  have hUpper := F.quarticStart_current_upper hn₂ hp o hMax iRank hMinimum
  dsimp only at hUpper
  rw [hMass] at hUpper
  change 2 * G.commonCurrent ≤ q * (2 * q) ^ (-(1 / p)) * Real.sqrt (1 - z) +
    1 / 16 at hUpper
  have hExp : -(1 / p) = -(r / 4) := by unfold r; ring
  rw [hExp] at hUpper
  exact quarticStart_count_contradiction hr hz ⟨hk₀, hkU⟩ hq hq₃₄ hCorr hEta hLower hUpper

end ACS12.Configuration

end QuarticStartCount

section QuarticStartRatio

namespace ACS12.Configuration

open Finset HighCurrent Pressure
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {n : ℕ} {p : ℝ} (F : Configuration n p)

private theorem quarticStart_hump_barycenter (hn : 2 ≤ n) (hp : 4 ≤ p)
    (o : Fin n) (hMax : ∀ j, F.mass j ≤ F.mass o) {β : ℝ}
    (hβ : 1 / (2 * (F.radialUnitSource hn o).radius)^2 < β)
    (hId : let G := F.radialUnitSource hn o
      let r := G.currentOrder.symm o
      let x := 1 / (2 * G.radius)^2
      (∑ j ∈ univ.erase r, G.currentReweightedMass r j * G.currentZeta r j ^ 2) * (β + x) =
        1 - x ^ 2 * G.currentReweightedTotal r) :
    let G := F.radialUnitSource hn o
    let r := G.currentOrder.symm o
    let x := 1 / (2 * G.radius)^2
    (∑ j ∈ univ.erase r, G.currentReweightedMass r j * G.currentZeta r j ^ 2) ≤
      (3 * β - x) ^ 2 / (4 * β) + 2 * Real.sqrt (3 * β) - 3 * Real.sqrt x +
        x * Real.sqrt x / (3 * β) := by
  let G := F.radialUnitSource hn o
  let r := G.currentOrder.symm o
  let S := (univ : Finset (Fin n)).erase r
  let x := 1 / (2 * G.radius)^2
  let ν := G.currentReweightedMass r
  let z := G.currentZeta r
  let y (j : Fin n) := x + z j ^ 2
  let D := ∑ j ∈ S, ν j * z j ^ 2
  let H := 1 - x ^ 2 * G.currentReweightedTotal r
  let B := 3 * β
  have hp₀ : 0 < p := by linarith only [hp]
  have hx : 0 < x := one_div_pos.mpr (sq_pos_of_pos (mul_pos zero_lt_two G.radius_pos))
  have hβ₀ : 0 < β := hx.trans hβ
  have hB : x < B := by dsimp only [B]; linarith only [hβ, hβ₀]
  have hLevel : 2 * G.coefficient * G.radius ^ 2 = 1 := by
    rw [← G.radial_row o]
    exact F.radialUnitSource_radial hn hp₀ o o
  have hTerm (j : Fin n) (hj : j ∈ S) : ν j * y j ^ 2 = ν j / G.currentChord r j ^ 4 := by
    have h := G.currentZeta_chord_identity (mem_erase.mp hj).1.symm
    change y j = 1 / G.currentChord r j ^ 2 at h
    rw [h]
    ring
  have hMoment : (∑ j ∈ S, ν j * (y j ^ 2 - x ^ 2)) = H := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    rw [sum_congr rfl hTerm, G.currentReweighted_radial, hLevel]
    unfold H currentReweightedTotal
    ring
  have hDβ : (∑ j ∈ S, ν j * z j ^ 2 * y j) = D * β := by
    have hE : (∑ j ∈ S, ν j * (y j ^ 2 - x ^ 2)) =
        (∑ j ∈ S, ν j * z j ^ 2 * y j) + D * x := by
      unfold D
      rw [sum_mul, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      dsimp only [y]
      ring
    rw [hE] at hMoment
    change D * (β + x) = H at hId
    linarith only [hId, hMoment]
  have hBase : (∑ j ∈ S, ν j * (z j ^ 2 * (1 - y j / B))) = (2 / 3) * D := by
    calc
      _ = D - (∑ j ∈ S, ν j * z j ^ 2 * y j) / B := by
        unfold D
        rw [sum_div, ← sum_sub_distrib]
        apply sum_congr rfl
        intro j _
        ring
      _ = _ := by
        rw [hDβ]
        dsimp only [B]
        field_simp [hβ₀.ne']
        ring
  have hHump := F.radialUnitSource_quartic_hump hn hp o hMax hB
  change (∑ j ∈ S, ν j * quarticHump x B (z j)) ≤ _ at hHump
  have hLo : (2 / 3) * D ≤ ∑ j ∈ S, ν j * quarticHump x B (z j) := by
    rw [← hBase]
    exact sum_le_sum (fun j hj =>
      mul_le_mul_of_nonneg_left (le_max_right _ _)
        (reweightedMass_nonneg (G.mass_pos _).le (G.currentChord_pos (mem_erase.mp hj).1).le))
  have hU := hLo.trans hHump
  change D ≤ _
  have hEq : 3 * ((B - x) ^ 2 / (4 * B)) = (3 * β - x) ^ 2 / (4 * β) := by
    dsimp only [B]
    field_simp [hβ₀.ne']
  linear_combination (3 / 2) * hU + hEq

/-- One actual maximum and one actual minimum give the strict 1/5 floor. -/
theorem quarticStart_mass_ratio_five {n : ℕ} {p : ℝ} (F : Configuration n p)
    (hn : 5 ≤ n) (hp : 4 ≤ p) (i j : Fin n) : F.mass i < 5*F.mass j := by
  obtain ⟨o,_,ho⟩ := (univ : Finset (Fin n)).exists_max_image F.mass ⟨⟨0,by omega⟩,mem_univ _⟩
  obtain ⟨m,_,hm⟩ := (univ : Finset (Fin n)).exists_min_image F.mass ⟨⟨0,by omega⟩,mem_univ _⟩
  have hn₂ : 2 ≤ n := by omega
  have hp₀ : 0 < p := by linarith
  let G := F.radialUnitSource hn₂ o
  let x := 1/(2*G.radius)^2
  let U := massTotal G.mass-1
  let q := G.mass m
  let W := G.currentReweightedTotal (G.currentOrder.symm o)
  have hoMax : ∀ k, F.mass k ≤ F.mass o := fun k => ho k (mem_univ k)
  have hmMin : ∀ k, F.mass m ≤ F.mass k := fun k => hm k (mem_univ k)
  by_contra! hBad
  have hq : 0 < q := G.mass_pos m
  have hqEq : q = F.mass m/F.mass o := F.radialUnitSource_mass hn₂ o m
  have hqSmall : q ≤ 1/5 := by
    rw [hqEq]
    apply (div_le_iff₀ (F.mass_pos o)).mpr
    linarith only [hBad,hoMax i,hmMin j]
  have hx : 0 < x := one_div_pos.mpr (sq_pos_of_pos (mul_pos zero_lt_two G.radius_pos))
  have hU : 1 ≤ U := by have h := F.radialUnitSource_totalMass_ge_two hn₂ o; dsimp [U]; linarith
  have hU₀ : 0 < U := by linarith
  have hT : U+4/5 ≤ massTotal G.mass-q := by dsimp [U]; linarith only [hqSmall]
  have hT₀ : 0 < U+4/5 := by linarith
  have hW : W ≤ U^(4/p) := F.radialUnitSource_reweightedTotal_holder hn₂ hp o
  have hR := F.radialUnitSource_row_moment_radius hn₂ hp₀ o m
  change 2*x ≤ massTotal G.mass/(massTotal G.mass-q)^(1+2/p) at hR
  rw [show massTotal G.mass=U+1 by unfold U; ring] at hR
  have hPow := Real.rpow_le_rpow hT₀.le hT (show 0 ≤ 1+2/p by positivity)
  rw [show massTotal G.mass=U+1 by unfold U; ring] at hPow
  have hR' := hR.trans (div_le_div_of_nonneg_left (show 0 ≤ U+1 by positivity [hU₀])
    (Real.rpow_pos_of_pos hT₀ _) hPow)
  have hScale : x*(U+4/5)^(2/p) ≤ 5/9 := by
    rw [Real.rpow_add hT₀,Real.rpow_one] at hR'
    have h := (le_div_iff₀ (mul_pos hT₀ (Real.rpow_pos_of_pos hT₀ _))).mp hR'
    apply (le_div_iff₀ (show (0:ℝ)<9 by norm_num)).mpr
    have h₁ : 0 ≤ (U+4/5)*(5/9-x*(U+4/5)^(2/p)) := by
      nlinarith only [h,hU]
    exact (le_of_not_gt fun hx => not_lt_of_ge h₁ (mul_neg_of_pos_of_neg hT₀ (by linarith)))
  have hUupper : U^(2/p) ≤ (U+4/5)^(2/p) := Real.rpow_le_rpow hU₀.le (by linarith) (by positivity)
  have hSqu := pow_le_pow_left₀ (show 0 ≤ x*U^(2/p) by positivity) ((mul_le_mul_of_nonneg_left hUupper hx.le).trans hScale) 2
  have hU4 : (U^(2/p))^2=U^(4/p) := by rw [← Real.rpow_mul_natCast hU₀.le]; congr 1; norm_num; ring
  rw [mul_pow,hU4] at hSqu
  have hBound : x^2*W ≤ 25/81 := by
    have h := mul_le_mul_of_nonneg_left hW (sq_nonneg x)
    nlinarith only [h,hSqu]
  let r := G.currentOrder.symm o
  let rm := G.currentOrder.symm m
  let H := 1 - x ^ 2 * W
  have hH : 0 < H := by dsimp only [H]; linarith only [hBound]
  have hHlower : 56 / 81 ≤ H := by dsimp only [H]; linarith only [hBound]
  obtain ⟨β, hβ, hId, _, hLower⟩ := F.radialUnitSource_quartic_barycenter hn₂ hp o hH
  have hMass : G.currentMasses rm = q := by
    simp only [currentMasses, Function.comp_apply, rm, Equiv.apply_symm_apply, q]
  have hMin (k : Fin n) : G.currentMasses rm ≤ G.currentMasses k := by
    rw [hMass]
    change G.mass m ≤ G.mass (G.currentOrder k)
    rw [F.radialUnitSource_mass, F.radialUnitSource_mass]
    exact div_le_div_of_nonneg_right (hmMin _) (F.mass_pos o).le
  have hUpper := F.radialUnitSource_quartic_ratio_current_upper hn₂ hp o hoMax rm hMin (hMass.symm ▸ hqSmall)
  have hHump := F.quarticStart_hump_barycenter hn₂ hp o hoMax hβ hId
  have hβcap := quarticBarycenter_ratio_mean hx.le hβ hHlower hId hLower hUpper
  have hβ₀ := hx.trans hβ
  have hA := quarticRatio_hump_scalar hx.le hβ hId hHump
  have hSq := pow_lt_pow_left₀ hβcap hβ₀.le (by decide : (2 : ℕ) ≠ 0)
  have hSqrt : Real.sqrt β < 1 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_lt_sqrt hβ₀.le (by norm_num; exact hβcap)
  have hB := mul_le_mul hβcap.le hSqrt.le (Real.sqrt_nonneg β) (by norm_num : (0 : ℝ) ≤ 1 / 4)
  nlinarith only [hHlower, hA, hSq, hB]

end ACS12.Configuration

end QuarticStartRatio

section QuarticStartPhysicalJoin

namespace ACS12.Configuration

open Finset Pressure

theorem quarticStart_massWeight_bounds {n : ℕ} {p : ℝ} (F : Configuration n p)
    (hn : 5 ≤ n) (hp : 4 ≤ p) :
    (∀ i, 1 / 5 ≤ (n : ℝ) * massWeight F.mass i) ∧ (∀ i, massWeight F.mass i ≤ 1 / 4) := by
  have hn₀ : 0 < n := by omega
  have hM := massTotal_pos hn₀ F.mass_pos
  obtain ⟨o, _, ho⟩ := (univ : Finset (Fin n)).exists_max_image F.mass
    ⟨⟨0, hn₀⟩, mem_univ _⟩
  have hMax (i : Fin n) : F.mass i ≤ F.mass o := ho i (mem_univ i)
  have hCnt := (lt_div_iff₀ (F.mass_pos o)).mp (F.quarticStart_massTotal_div_mass_gt_four hn hp o hMax)
  constructor
  · intro i
    have h := sum_le_sum (s := univ) (fun j _ => (F.quarticStart_mass_ratio_five hn hp j i).le)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    change massTotal F.mass ≤ (n : ℝ) * (5 * F.mass i) at h
    change 1 / 5 ≤ (n : ℝ) * (F.mass i / massTotal F.mass)
    rw [← mul_div_assoc, le_div_iff₀ hM]
    linarith only [h]
  · intro i
    apply (div_le_iff₀ hM).mpr
    linarith only [hMax i, hCnt]

end ACS12.Configuration

end QuarticStartPhysicalJoin
