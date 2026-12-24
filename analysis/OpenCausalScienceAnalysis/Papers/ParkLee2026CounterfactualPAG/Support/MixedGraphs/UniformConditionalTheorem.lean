import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.UniformConditionalSufficiency
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.UniformNecessityExplicit

/-! Nondegenerate graph-uniform conditional reduction for one fixed symbolic
query and experiment collection. The symbolic cancellation is common to all
admissible finite alphabets. -/

namespace CtfLean.UniformConditionalTheorem

open WorldTerms FiniteExogenous Congruence ComparisonCongruence ComparisonEquivalence
open TaggedAlphabet NormalizedComponentAtoms NormalizedEventFactorization
open RenamedFactorProduct TermRatioSemantics UniformEvidenceReduction NamedLocalCriterion
open SymbolicFactorCancellation ComparisonResponsePredicates
open NormalizedFactorCancellation FixedDomainEventCancellation CompletedRatioCriterion
open NamedNormalizedEventFactors NamedCompletedEventFactors
open UniformNecessityExplicit
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {Name : V → Type} {graph : Graph V}
variable [∀ v, Fintype (Name v)]
variable {Experiment : Type}

local notation "Atoms" => List (TermAtom Name graph)

noncomputable section
open Classical

set_option maxHeartbeats 500000 in
theorem graph_uniform_conditional_reduction
    (experimentNodes : Experiment → List V) (bidirected : V → V → Prop)
    (symmetric : ∀ x y, bidirected x y → bidirected y x)
    (outcome evidence : Atoms) (jointConsistent : ¬ Inconsistent (outcome ++ evidence))
    (evidenceConsistent : ¬ Inconsistent evidence) :
    UniformConditionalIdentifiable experimentNodes bidirected outcome evidence ↔
      EveryResidualFactorIdentifiable experimentNodes bidirected
        (factorsOf bidirected (outcome ++ evidence)) (factorsOf bidirected evidence) := by
  classical
  let left := factorsOf bidirected (outcome ++ evidence)
  let right := factorsOf bidirected evidence
  let tagBound (atoms : Atoms) (v : V) :=
    namedValueCount atoms v + 2 * unnamedClassCount atoms v + 1
  let comparisonBound := collectionThreshold (crossPairs left right)
  let threshold (v : V) := max (comparisonBound v)
    (max (tagBound (outcome ++ evidence) v) (tagBound evidence v))
  change _ ↔ EveryResidualFactorIdentifiable experimentNodes bidirected left right
  constructor
  · intro condition factor survivor survives
    apply uniform_conditional_implies_uniform_factor experimentNodes bidirected outcome evidence
      factor.val threshold _ condition
    intro alphabet preserved room localConditional
    let _ := responseTableFintype (graph := graph) alphabet
    let names := alphabet.interpret
    let valid := globally_preserves_collection alphabet preserved (left ++ right)
    have capacity (v : V) : threshold v ≤ Fintype.card (alphabet.carrier v) :=
      (le_max_right _ _).trans (room v)
    have atLeastTwo (v : V) : 1 < Fintype.card (alphabet.carrier v) :=
      lt_of_lt_of_le (by decide : 1 < 2) ((le_max_left _ _).trans (room v))
    have leftRoom (v : V) : tagBound (outcome ++ evidence) v ≤ Fintype.card (alphabet.carrier v) :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (capacity v))
    have rightRoom (v : V) : tagBound evidence v ≤ Fintype.card (alphabet.carrier v) :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (capacity v))
    have compareRoom (v : V) : comparisonBound v ≤ Fintype.card (alphabet.carrier v) :=
      (le_max_left _ _).trans (capacity v)
    have leftFactorization := instantiated_completed_event_factorization (bidirected := bidirected)
      (outcome ++ evidence) names alphabet.reference (distinct_alternative alphabet atLeastTwo)
      jointConsistent preserved leftRoom symmetric atLeastTwo
    have rightFactorization := instantiated_completed_event_factorization (bidirected := bidirected)
      evidence names alphabet.reference (distinct_alternative alphabet atLeastTwo)
      evidenceConsistent preserved rightRoom symmetric atLeastTwo
    rw [← predicates_of_factors bidirected (outcome ++ evidence) alphabet] at leftFactorization
    rw [← predicates_of_factors bidirected evidence alphabet] at rightFactorization
    exact local_factor_of_symbolic_residual alphabet experimentNodes bidirected symmetric atLeastTwo
      outcome evidence left right valid compareRoom leftFactorization rightFactorization factor survives localConditional
  · exact graph_uniform_conditional_sufficient experimentNodes bidirected symmetric outcome evidence
      jointConsistent evidenceConsistent

#print axioms graph_uniform_conditional_reduction

end
end CtfLean.UniformConditionalTheorem
