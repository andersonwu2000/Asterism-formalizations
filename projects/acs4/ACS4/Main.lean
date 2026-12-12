import ACS4.SimCore
import ACS4.SimPipeline

/-!
# Main theorems

The simultaneous radial fall is excluded by combining the pipeline
(`simCoreSeq_of_counterexample`: a counterexample sequence yields core exit
data) with the core contradiction (`sim_core_contradiction`). The chain of
reductions proved earlier then gives the dominant-middle exclusion and the
negative answer to universal P₃, with no remaining hypothesis.
-/

noncomputable section
namespace ACS4

/-- The simultaneous radial fall admits no BBB (the last open input). -/
theorem simultaneousRadialExclusion : SimultaneousRadialExclusion := by
  intro a c ha hc A hE
  by_contra hcon
  obtain ⟨k, B, hk, hB, ⟨S⟩⟩ := simCoreSeq_of_counterexample a c ha hc A hE hcon
  exact sim_core_contradiction a c k B ha hc hk hB S.ε S.ε_pos S.ε_tendsto S.o S.s S.t₂
    S.Λ S.ω (fun j => relRS (S.o j) (S.s j) (S.Λ j) (S.ω j)) (fun j => rfl)
    S.Λ_pos S.ω_norm S.s_lt S.domain_sub S.area_ne S.area_end S.middle_end
    S.geo S.v_im S.v_re_pos S.rr_one S.face S.anti_pos S.cone S.balance
    S.nu1_le S.nu2_le S.Aq_le S.Cq_le S.eKep1_tendsto S.eKep2_tendsto

/-- **Dominant-middle exclusion.** For all a, c > 0 there is ε₀ > 0 such that for
every 0 < ε < ε₀ no orbit at masses (εa, 1, εc) realizes the raw word BBB. -/
theorem dominantMiddleExclusion : DominantMiddleExclusion :=
  dominantMiddleExclusion_of_comparable
    (comparableGapExclusion_of_radial
      (comparableRadialExclusion_of_simultaneous simultaneousRadialExclusion))

/-- **Negative answer to universal P₃.** Not every raw word of length three is
realized at every positive mass triple. -/
theorem not_universal_three : ¬ UniversalWords 3 :=
  not_universal_three_of_exclusion dominantMiddleExclusion

end ACS4
