import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ExecutableUnconditionalDecision
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.UnconditionalDecision

/-! Relate the executable original-query decision to measurable
identifiability and the supplied-kernel expression contract. -/

namespace CtfLean.ExecutableEvidenceOracle

open WorldTerms Congruence ExecutableCongruence ExecutableIdentify
open ExecutableUnconditionalDecision IntrinsicKernelPath
open UnconditionalDecision UniformEvidenceReduction

variable {V : Type} [Fintype V]
variable {Name : V → Type}
variable {graph : Graph V} {bidirected : V → V → Prop} {Experiment : Type}

theorem structural_success_iff_accepts (experiments : Experiment → List V)
    (atoms : List (TermAtom Name graph)) :
    StructuralSuccess atoms bidirected experiments ↔ Accepts experiments bidirected atoms := by
  constructor
  · rintro (impossible | ⟨_, unique, guards, available⟩)
    · exact .inl impossible
    · exact .inr ⟨unique, guards, available⟩
  · rintro (impossible | ⟨unique, guards, available⟩)
    · exact .inl impossible
    · by_cases impossible : Inconsistent atoms
      · exact .inl impossible
      · exact .inr ⟨impossible, unique, guards, available⟩

variable [DecidableEq V] [∀ v, Fintype (Name v)] [∀ v, DecidableEq (Name v)]

theorem executable_decision_correct (parents : Parents graph)
    (parentComplete : ∀ (x p : V) (edge : graph.parent p x), ⟨p, edge⟩ ∈ parents x)
    (table : EdgeTable V) (sameGraph : table.graph = ambient graph bidirected)
    (vertices : List V) (covers : ∀ v, v ∈ vertices)
    (experimentIDs : List Experiment) (completeExperiments : ∀ q, q ∈ experimentIDs)
    (experiments : Experiment → List V) (atoms : List (TermAtom Name graph))
    (symmetric : ∀ v w, bidirected v w → bidirected w v)
    (guardWitness : InconsistentDistrictCounterpairs (Name := Name) (graph := graph) experiments bidirected) :
    decideUnconditional parents parentComplete table vertices experimentIDs experiments atoms = true ↔
      UniformMeasurableFactorIdentifiable experiments bidirected atoms :=
  (decideUnconditional_spec parents parentComplete atoms table sameGraph vertices covers
    experimentIDs completeExperiments experiments).trans
    ((structural_success_iff_accepts experiments atoms).trans
      (unconditional_checks_iff_measurable experiments bidirected symmetric guardWitness atoms))

#print axioms executable_decision_correct

end CtfLean.ExecutableEvidenceOracle
