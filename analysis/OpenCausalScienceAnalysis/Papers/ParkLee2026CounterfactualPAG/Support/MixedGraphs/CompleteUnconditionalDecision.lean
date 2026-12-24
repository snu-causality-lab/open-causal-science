import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CanonicalInconsistentDistrict
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.DistrictFiniteBlocks
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.UnconditionalDecision
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ExecutableEvidenceOracle

/-! Supply the selected-row failure witness to the unconditional
classification and use that classification as the conditional oracle. -/

namespace CtfLean.CompleteUnconditionalDecision

open WorldTerms UniformConditionalTheorem UniformEvidenceReduction
open DistrictFiniteBlocks CanonicalInconsistentDistrict UnconditionalDecision
open Congruence
open ExecutableCongruence ExecutableIdentify ExecutableUnconditionalDecision IntrinsicKernelPath
open ExecutableEvidenceOracle

variable {V : Type} [Fintype V] [DecidableEq V]
variable {Name : V → Type} [∀ v, Fintype (Name v)]
variable {graph : Graph V} {Experiment : Type}

theorem inconsistent_district_counterpairs
    (experiments : Experiment → List V) (bidirected : V → V → Prop)
    (symmetric : ∀ a b, bidirected a b → bidirected b a) :
    InconsistentDistrictCounterpairs (Name := Name) (graph := graph) experiments bidirected := by
  intro atoms consistent unique target district inconsistent
  obtain ⟨block, members, inside⟩ := district_as_connected_finset symmetric district
  apply inconsistent_district_finite_counterpair experiments atoms consistent unique symmetric block inside
  have equality : target = fun v => v ∈ block.val :=
    funext fun v => propext (members v)
  simpa only [← equality] using inconsistent

theorem unconditional_correct
    (experiments : Experiment → List V) (bidirected : V → V → Prop)
    (symmetric : ∀ a b, bidirected a b → bidirected b a)
    (atoms : List (TermAtom Name graph)) :
    Accepts experiments bidirected atoms ↔ UniformMeasurableFactorIdentifiable experiments bidirected atoms :=
  unconditional_checks_iff_measurable experiments bidirected symmetric
    (inconsistent_district_counterpairs experiments bidirected symmetric) atoms

theorem executable_unconditional_correct [∀ v, DecidableEq (Name v)]
    (experiments : Experiment → List V) (bidirected : V → V → Prop)
    (symmetric : ∀ a b, bidirected a b → bidirected b a)
    (parents : Parents graph) (complete : ∀ (x p : V) (edge : graph.parent p x), ⟨p, edge⟩ ∈ parents x)
    (table : EdgeTable V) (sameGraph : table.graph = ambient graph bidirected)
    (vertices : List V) (covers : ∀ x, x ∈ vertices)
    (experimentIDs : List Experiment) (completeExperiments : ∀ q, q ∈ experimentIDs)
    (atoms : List (TermAtom Name graph)) :
    decideUnconditional parents complete table vertices experimentIDs experiments atoms = true ↔
      UniformMeasurableFactorIdentifiable experiments bidirected atoms :=
  executable_decision_correct parents complete table sameGraph vertices covers experimentIDs completeExperiments
    experiments atoms symmetric (inconsistent_district_counterpairs experiments bidirected symmetric)

theorem conditional_correct
    (experiments : Experiment → List V) (bidirected : V → V → Prop)
    (symmetric : ∀ a b, bidirected a b → bidirected b a)
    (outcome evidence : List (TermAtom Name graph)) :
    (conditionalOracleAnswer (fun atoms => (checkUnconditional experiments bidirected symmetric
      (inconsistent_district_counterpairs experiments bidirected symmetric) atoms).reply)
      symmetric outcome evidence).accepted = true ↔
      UniformMeasurableConditionalIdentifiable experiments bidirected outcome evidence :=
  conditional_using_unconditional_checks experiments bidirected symmetric
    (inconsistent_district_counterpairs experiments bidirected symmetric) outcome evidence

#print axioms inconsistent_district_counterpairs
#print axioms unconditional_correct
#print axioms executable_unconditional_correct
#print axioms conditional_correct

end CtfLean.CompleteUnconditionalDecision
