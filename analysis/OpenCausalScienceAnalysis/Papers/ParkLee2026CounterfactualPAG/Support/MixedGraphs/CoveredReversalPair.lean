import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CoveredReversalBow
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ProjectionMSeparation

/-! Both sides of the legitimate reversal have covered parent sets
and share the same intermediate spouse graph. -/

namespace CtfLean.CoveredReversalPair

open BowDownward LatentProjection MaximalProjectionCompletion MSeparation
open LEGMarkSelection LEGMarkSchedule MAGMarkExtension ProjectionMSeparation
open CoveredMarkLegitimacy CoveredObservationalSubstitution CoveredObservationRepresentation
open WorldTerms FiniteExogenous HiddenElimination FiniteProjectionCover

variable {V : Type} {g : Diagram V} {a b : V}

def reverseCoveredArrow (g : Diagram V) (a b : V) : Diagram V :=
  ⟨fun x y => DeleteArrow g a b x y ∨ (x = b ∧ y = a), g.bidirected⟩

private theorem covered_endpoints_distinct (mag : BaseMAG g) (covered : CoveredDirectedEdge g a b) : a ≠ b := by
  intro eq
  subst b
  exact mag.acyclic _ _ covered.arrow (.refl _)

theorem reverse_edge_is_covered (mag : BaseMAG g) (covered : CoveredDirectedEdge g a b) :
    CoveredDirectedEdge (reverseCoveredArrow g a b) b a := by
  have disjoint := covered_endpoints_distinct mag covered
  refine ⟨.inr ⟨rfl,rfl⟩, ?_, fun x => (covered.spouses x).symm⟩
  intro p
  constructor
  · rintro (old | new)
    · have notSource : p ≠ a := by
        intro eq
        subst p
        exact mag.acyclic _ _ old.1 (.refl a)
      exact .inl (.inl ⟨(covered.parents p).mpr (.inl old.1), fun cut => notSource cut.1⟩)
    · exact .inr new.1
  · rintro ((old | new) | newlyParent)
    · have isNotSource : p ≠ a := fun same => old.2 ⟨same,rfl⟩
      have oldParent := ((covered.parents p).mp old.1).resolve_right isNotSource
      exact .inl ⟨oldParent, fun forbidden => disjoint forbidden.2⟩
    · exact (disjoint new.2.symm).elim
    · exact .inr ⟨newlyParent,rfl⟩

theorem reversed_mark_change_same_intermediate (mag : BaseMAG g) (covered : CoveredDirectedEdge g a b) :
    SameMarkedEdges (markChanged (reverseCoveredArrow g a b) b a) (markChanged g a b) := by
  have notOldReverse : ¬ g.directed b a := fun old =>
    mag.acyclic _ _ covered.arrow (.tail (.refl b) old)
  refine ⟨?_, ?_⟩
  · intro x y
    constructor
    · rintro ⟨old | edge, notNew⟩
      · exact old
      · exact (notNew edge).elim
    · intro kept
      exact ⟨.inl kept, fun ⟨rfl,rfl⟩ => notOldReverse kept.1⟩
  · intro x y
    constructor
    · rintro ((old | new) | (old | new))
      · exact .inl (.inl old)
      · exact .inr (.inr ⟨new.2,new.1⟩)
      · exact .inr (.inl old)
      · exact .inl (.inr ⟨new.2,new.1⟩)
    · rintro ((old | new) | (old | new))
      · exact .inl (.inl old)
      · exact .inr (.inr ⟨new.2,new.1⟩)
      · exact .inr (.inl old)
      · exact .inl (.inr ⟨new.2,new.1⟩)

theorem covered_reversal_shares_intermediate_MAG (mag : BaseMAG g) (covered : CoveredDirectedEdge g a b)
    (reverseMAG : BaseMAG (reverseCoveredArrow g a b)) :
    let n := markChanged g a b
    BaseMAG n ∧ MarkovEquivalent g n ∧ MarkovEquivalent (reverseCoveredArrow g a b) n := by
  obtain ⟨nMAG, forward⟩ := covered_mark_change_is_legitimate mag covered
  obtain ⟨reversedNMAG, backward⟩ := covered_mark_change_is_legitimate reverseMAG (reverse_edge_is_covered mag covered)
  let nRev := markChanged (reverseCoveredArrow g a b) b a
  have reflProj : ProjectsTo nRev nRev :=
    ⟨fun s t => (dagProjectedAdj_iff nRev s t).symm.trans (base_dag_adj_iff reversedNMAG s t),
      fun s t => (dagProjectedDirected_iff nRev s t).symm.trans (base_dag_directed_iff reversedNMAG s t),
      fun s t => (dagProjectedBidirected_iff nRev s t).symm.trans (base_dag_bidirected_iff reversedNMAG s t)⟩
  have equivalent := maximal_projection_markov_equivalent
    (fun _ _ e => reversedNMAG.acyclic _ _ e)
    (transfer_projection_across_same_marks reflProj (reversed_mark_change_same_intermediate mag covered))
  exact ⟨nMAG, forward, MarkovEquivalent.trans backward equivalent⟩

universe v w
variable {Root : Type} {Value : V → Type v} {RootValue : Root → Type w}
variable {graph : Graph V}

/-- A direct SCM on the reversed side also has an observationally
identical representation on the very same intermediate graph. -/
theorem reversed_edge_has_common_observation_representative (scm : RootSCM Value RootValue graph)
    (mag : BaseMAG g) (covered : CoveredDirectedEdge g a b) (reverseMAG : BaseMAG (reverseCoveredArrow g a b))
    (directedMatches : ∀ x y, graph.parent x y ↔ (reverseCoveredArrow g a b).directed x y)
    (rootScopes : RootScopesIn scm (reverseCoveredArrow g a b)) (finite : Enumerated V) :
    MarkovEquivalent (reverseCoveredArrow g a b) (markChanged g a b) ∧
      Nonempty (ObservationRepresentative scm (markChanged g a b)) := by
  have reverseCovered := reverse_edge_is_covered mag covered
  have same := reversed_mark_change_same_intermediate mag covered
  obtain ⟨ranked, updated, exactDirected, compatible, _, pointwise⟩ :=
    covered_edge_observational_transfer scm directedMatches reverseCovered.arrow
      (fun p edge => (reverseCovered.parents p).mpr (.inl edge)) rootScopes (fun p => (reverseCovered.spouses p).mp) finite
  let target := markChanged g a b
  have clique (root : Root) : Clique (Spouses target) (updated.scope root) :=
    fun x y diff first last => (same.spouses x y).mp (compatible root x y diff first last)
  have fits (root : Root) := clique_maximal_extension finite (Spouses target) (updated.scope root) (clique root)
  let group (root : Root) := Classical.choose (fits root)
  have coveredScopes (root : Root) : ∀ x, updated.scope root x → (group root).val x :=
    Classical.choose_spec (fits root)
  let final := rootsGroupedByClique updated group coveredScopes
  refine ⟨(covered_reversal_shares_intermediate_MAG mag covered reverseMAG).2.2,
    ⟨ranked, fun x y => (exactDirected x y).trans (same.directed x y),
      group, final, fun _ _ => Iff.rfl, ?_⟩⟩
  intro state
  exact (funext (grouped_clique_roots_preserve_hard updated group coveredScopes state (fun _ => none))).trans
    (pointwise state)

#print axioms reverse_edge_is_covered
#print axioms covered_reversal_shares_intermediate_MAG
#print axioms reversed_edge_has_common_observation_representative

end CtfLean.CoveredReversalPair
