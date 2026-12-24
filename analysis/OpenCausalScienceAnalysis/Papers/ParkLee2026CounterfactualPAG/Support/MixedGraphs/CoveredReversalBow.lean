import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CoveredObservationRepresentation
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ProjectionMConnection

/-! Put the original arrow back as an inactive argument over the
intermediate spouse model. Its bow projection recovers the original MAG. -/

namespace CtfLean.CoveredReversalBow

open WorldTerms FiniteExogenous HiddenElimination ObservedProjection
open BowDownward LatentProjection MaximalProjectionCompletion MSeparation
open MAGMarkExtension LEGMarkSelection LEGMarkSchedule ProjectionMConnection
open FiniteProjectionCover CoveredMarkLegitimacy CoveredObservationalSubstitution

universe v w
variable {V Root : Type} {Value : V → Type v} {RootValue : Root → Type w}
variable {graph : Graph V}

private theorem base_projects_to_itself {diagram : Diagram V} (mag : BaseMAG diagram) :
    ProjectsTo diagram diagram :=
  ⟨fun s t => (dagProjectedAdj_iff diagram s t).symm.trans (base_dag_adj_iff mag s t),
    fun s t => (dagProjectedDirected_iff diagram s t).symm.trans (base_dag_directed_iff mag s t),
    fun s t => (dagProjectedBidirected_iff diagram s t).symm.trans (base_dag_bidirected_iff mag s t)⟩

theorem covered_bow_projects_back {diagram : Diagram V} {a b : V} (mag : BaseMAG diagram)
    (covered : CoveredDirectedEdge diagram a b) :
    let intermediate := markChanged diagram a b
    let augmented := addDirected intermediate a b
    Acyclic augmented ∧ ProjectsTo augmented diagram ∧ Includes diagram augmented := by
  obtain ⟨intermediateMAG, equiv⟩ := covered_mark_change_is_legitimate mag covered
  have change := reverse_mark_change covered.arrow
  have ⟨acyclic, projects⟩ := one_mark_extension_direct
    (fun _ _ edge => intermediateMAG.acyclic _ _ edge) (base_projects_to_itself intermediateMAG) mag change
    (MarkovEquivalent.symm equiv)
  exact ⟨acyclic, projects, fun _ _ edge => (change.directed _ _).mp edge, fun _ _ spouse => .inl spouse⟩

theorem intermediate_scm_embeds_in_bow (scm : RootSCM Value RootValue graph)
    {diagram : Diagram V} {a b : V} (mag : BaseMAG diagram)
    (paired : Spouses diagram a b)
    (directedMatches : ∀ x y, graph.parent x y ↔ diagram.directed x y)
    (rootScopes : RootScopesIn scm diagram) :
    ∃ nextGraph : Graph V, ∃ next : RootSCM Value RootValue nextGraph,
      (∀ x y, nextGraph.parent x y ↔ (addDirected diagram a b).directed x y) ∧
      (∀ i x, next.scope i x ↔ scm.scope i x) ∧ RootScopesIn next (addDirected diagram a b) ∧
      ∀ state hard x, runHard next.toModel state hard x = runHard scm.toModel state hard x := by
  have noReverse : ¬ Ancestor graph.parent b a := by
    intro path
    exact (mag.ancestral a b paired).2
      (ancestor_mono (fun x y edge => (directedMatches x y).mp edge) path)
  refine ⟨addArrow graph a b noReverse, withInactiveArrow scm a b noReverse,
    fun x y => or_congr (directedMatches x y) Iff.rfl, fun _ _ => Iff.rfl, rootScopes, ?_⟩
  exact inactive_arrow_preserves_hard scm a b noReverse

#print axioms covered_bow_projects_back
#print axioms intermediate_scm_embeds_in_bow

end CtfLean.CoveredReversalBow
