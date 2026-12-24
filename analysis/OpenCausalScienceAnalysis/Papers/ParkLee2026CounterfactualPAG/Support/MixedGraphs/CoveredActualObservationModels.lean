import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CoveredReversalPair

/-! Finite direct SCM inputs on the two sides of a covered reversal
transfer to its intermediate spouse diagram with equal cell tables. -/

namespace CtfLean.CoveredActualObservationModels

open WorldTerms FiniteExogenous HiddenElimination
open BowDownward LatentProjection LEGMarkSelection MAGMarkExtension FiniteProjectionCover
open CoveredMarkLegitimacy CoveredObservationalSubstitution CoveredObservationRepresentation
open CoveredReversalBow CoveredReversalPair

universe v w
variable {V : Type} {Value : V → Type v} {Weight : Type w}
variable [Zero Weight] [One Weight] [Add Weight] [LE Weight] [Mul Weight]

/-- A stochastic direct model over typed finite observed alphabets.
All original primitive root scopes fit the spouse diagram. -/
structure FiniteDirectSCM (Value : V → Type v) (Weight : Type w)
    [Zero Weight] [One Weight] [Add Weight] [LE Weight] [Mul Weight] (diagram : Diagram V) where
  Root : Type
  RootValue : Root → Type v
  graph : Graph V
  scm : RootSCM Value RootValue graph
  exactParent : ∀ x y, graph.parent x y ↔ diagram.directed x y
  scopesCompatible : RootScopesIn scm diagram
  finiteRoots : Enumerated Root
  finiteRootValues : ∀ i, Enumerated (RootValue i)
  defaultRootValues : RootState RootValue
  law : FinitelyAdditiveProbability (RootState RootValue) Weight
  independent : ∀ left right : Root → Prop, (∀ root, left root → ¬ right root) →
    Independent law.mass (restrictBlock left) (restrictBlock right)

def observedTable {diagram : Diagram V} (model : FiniteDirectSCM Value Weight diagram)
    (cell : Valuation Value) : Weight :=
  model.law.mass (fun state => runHard model.scm.toModel state (fun _ => none) = cell)

def ActualFiniteObservation (Value : V → Type v) (Weight : Type w)
    [Zero Weight] [One Weight] [Add Weight] [LE Weight] [Mul Weight]
    (diagram : Diagram V) (observed : Valuation Value → Weight) : Prop :=
  ∃ model : FiniteDirectSCM Value Weight diagram, observedTable model = observed

private theorem enumerate_subtype {A : Type} (all : Enumerated A) (criterion : A → Prop) :
    Enumerated (Subtype criterion) := by
  classical
  obtain ⟨entries, complete⟩ := all
  let filter (a : A) : Option (Subtype criterion) :=
    if yes : criterion a then some ⟨a, yes⟩ else none
  refine ⟨entries.filterMap filter, fun value => ?_⟩
  exact List.mem_filterMap.mpr ⟨value.val, complete value.val, by simp only [filter, dite_eq_left value.property]⟩

private theorem group_values_enumerated {source : Diagram V}
    (model : FiniteDirectSCM Value Weight source)
    {Group : Type} (group : model.Root → Group) (key : Group) :
    Enumerated (GroupedSlots model.RootValue group key) :=
  enumerated_pi (enumerate_subtype model.finiteRoots (fun i => group i = key))
    (fun key => model.finiteRootValues key.val) (fun key => model.defaultRootValues key.val)

private def model_from_representative {source target : Diagram V}
    (model : FiniteDirectSCM Value Weight source) (finite : Enumerated V)
    (final : ObservationRepresentative model.scm target) : FiniteDirectSCM Value Weight target where
  Root := MaximalClique (Spouses target)
  RootValue := GroupedSlots model.RootValue final.group
  graph := final.ranked
  scm := final.scm
  exactParent := final.exactParents
  scopesCompatible K _ _ different u v :=
    K.property.1 _ _ different ((final.exactScope _ _).mp u) ((final.exactScope _ _).mp v)
  finiteRoots := maximal_cliques_enumerated finite (Spouses target)
  finiteRootValues := group_values_enumerated model final.group
  defaultRootValues := groupState final.group model.defaultRootValues
  law := model.law.map (groupState final.group)
  independent := observation_representative_roots_independent final model.law.mass model.independent

private theorem model_from_representative_same_table {source target : Diagram V}
    (model : FiniteDirectSCM Value Weight source) (finite : Enumerated V)
    (final : ObservationRepresentative model.scm target) :
    observedTable (model_from_representative model finite final) = observedTable model := by
  funext cell
  exact congrFun (observation_representative_equal_law final model.law.mass) (fun value => value = cell)

theorem forward_actual_observation_transfers {diagram : Diagram V} {a b : V}
    (mag : BaseMAG diagram) (covered : CoveredDirectedEdge diagram a b) (finite : Enumerated V)
    {observed : Valuation Value → Weight} (actual : ActualFiniteObservation Value Weight diagram observed) :
    ActualFiniteObservation Value Weight (markChanged diagram a b) observed := by
  obtain ⟨source, observer⟩ := actual
  obtain ⟨_, _, ⟨final⟩⟩ := covered_edge_has_observation_representative source.scm mag covered
    source.exactParent source.scopesCompatible finite
  exact ⟨model_from_representative source finite final,
    (model_from_representative_same_table source finite final).trans observer⟩

theorem reversed_actual_observation_transfers {diagram : Diagram V} {a b : V}
    (mag : BaseMAG diagram) (covered : CoveredDirectedEdge diagram a b)
    (reverseMAG : BaseMAG (reverseCoveredArrow diagram a b)) (finite : Enumerated V)
    {observed : Valuation Value → Weight}
    (actual : ActualFiniteObservation Value Weight (reverseCoveredArrow diagram a b) observed) :
    ActualFiniteObservation Value Weight (markChanged diagram a b) observed := by
  obtain ⟨source, observer⟩ := actual
  obtain ⟨_, ⟨final⟩⟩ := reversed_edge_has_common_observation_representative source.scm mag covered reverseMAG
    source.exactParent source.scopesCompatible finite
  exact ⟨model_from_representative source finite final,
    (model_from_representative_same_table source finite final).trans observer⟩

theorem actual_observation_transfers_to_bow {diagram : Diagram V} {a b : V}
    (mag : BaseMAG diagram) (paired : Spouses diagram a b)
    {observed : Valuation Value → Weight} (actual : ActualFiniteObservation Value Weight diagram observed) :
    ActualFiniteObservation Value Weight (addDirected diagram a b) observed := by
  obtain ⟨source, observation⟩ := actual
  obtain ⟨nextGraph, next, parents, _, scopes, equals⟩ :=
    intermediate_scm_embeds_in_bow source.scm mag paired source.exactParent source.scopesCompatible
  let extended : FiniteDirectSCM Value Weight (addDirected diagram a b) :=
    ⟨source.Root, source.RootValue, nextGraph, next, parents, scopes, source.finiteRoots,
      source.finiteRootValues, source.defaultRootValues, source.law, source.independent⟩
  refine ⟨extended, ?_⟩
  rw [← observation]
  funext cell
  unfold observedTable
  change source.law.mass (fun state => runHard next.toModel state (fun _ => none) = cell) =
    source.law.mass (fun state => runHard source.scm.toModel state (fun _ => none) = cell)
  apply congrArg source.law.mass
  funext state
  rw [show runHard next.toModel state (fun _ => none) = runHard source.scm.toModel state (fun _ => none) from
    funext (equals state (fun _ => none))]

#print axioms forward_actual_observation_transfers
#print axioms reversed_actual_observation_transfers
#print axioms actual_observation_transfers_to_bow

end CtfLean.CoveredActualObservationModels
