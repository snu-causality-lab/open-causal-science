import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CoveredActualObservationModels

/-! Either directed bow over the common spouse intermediate maximally
projects to its corresponding covered orientation. -/

namespace CtfLean.CoveredTwoBows

open BowDownward LatentProjection MaximalProjectionCompletion MSeparation
open MAGMarkExtension LEGMarkSelection LEGMarkSchedule ProjectionMConnection
open FiniteProjectionCover CoveredMarkLegitimacy CoveredReversalBow CoveredReversalPair

variable {V : Type} {g : Diagram V} {a b : V}

theorem common_intermediate_bow_projects_to_reverse (mag : BaseMAG g)
    (covered : CoveredDirectedEdge g a b) (reverseMAG : BaseMAG (reverseCoveredArrow g a b)) :
    let intermediate := markChanged g a b
    let augmented := addDirected intermediate b a
    Acyclic augmented ∧ ProjectsTo augmented (reverseCoveredArrow g a b) ∧
      Includes (reverseCoveredArrow g a b) augmented := by
  obtain ⟨nMAG, _, reverseEquiv⟩ := covered_reversal_shares_intermediate_MAG mag covered reverseMAG
  let intermediate := markChanged g a b
  have self : ProjectsTo intermediate intermediate :=
    ⟨fun s t => (dagProjectedAdj_iff intermediate s t).symm.trans (base_dag_adj_iff nMAG s t),
      fun s t => (dagProjectedDirected_iff intermediate s t).symm.trans (base_dag_directed_iff nMAG s t),
      fun s t => (dagProjectedBidirected_iff intermediate s t).symm.trans (base_dag_bidirected_iff nMAG s t)⟩
  have reassigned := reverse_mark_change (reverse_edge_is_covered mag covered).arrow
  have common := reversed_mark_change_same_intermediate mag covered
  have change : ChangesMark intermediate (reverseCoveredArrow g a b) b a :=
    ⟨(common.spouses b a).mp reassigned.before,
      fun x y => (reassigned.directed x y).trans (or_congr (common.directed x y) Iff.rfl),
      fun x y => (common.skeleton x y).symm.trans (reassigned.sameSkeleton x y)⟩
  have ⟨acyclic, projected⟩ := one_mark_extension_direct
    (fun _ _ e => nMAG.acyclic _ _ e) self reverseMAG change (MarkovEquivalent.symm reverseEquiv)
  exact ⟨acyclic, projected, fun _ _ edge => (change.directed _ _).mp edge, fun _ _ edge => .inl edge⟩

#print axioms common_intermediate_bow_projects_to_reverse

end CtfLean.CoveredTwoBows
