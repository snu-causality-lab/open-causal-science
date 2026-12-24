import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.NamedLocalCriterion
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.SymbolicResidualMembership

/-! Apply fixed-domain necessity to one concrete residual-predicate
membership, without comparing dependent collections of local facts. -/

namespace CtfLean.UniformNecessityExplicit

open WorldTerms FiniteExogenous ComparisonEquivalence ComparisonResponsePredicates
open SymbolicFactorCancellation UniformEvidenceReduction NamedLocalCriterion FixedDomainEventCancellation

variable {V : Type} [Fintype V] [DecidableEq V] {Name : V → Type} {graph : Graph V}
variable [∀ x, Fintype (Name x)] {Experiment : Type}

local notation "Atoms" => List (TermAtom Name graph)

noncomputable section
open Classical

private theorem member_sub_irrel {A : Type*} {left right : Multiset A} {a : A}
    {first second : DecidableEq A} (member : a ∈ @Multiset.sub A first left right) :
    a ∈ @Multiset.sub A second left right := by
  have same : first = second := Subsingleton.elim _ _
  exact same ▸ member

set_option maxHeartbeats 500000 in
theorem local_factor_of_symbolic_residual
    (alphabet : NamedAlphabet Name)
    [∀ x, DecidableEq (alphabet.carrier x)] [∀ x, Fintype (ResponseTable alphabet.carrier graph x)]
    [∀ x, DecidableEq (ResponseTable alphabet.carrier graph x)]
    (experiments : Experiment → List V) (bidirected : V → V → Prop)
    (symmetric : ∀ x y, bidirected x y → bidirected y x)
    (atLeastTwo : ∀ x, 1 < Fintype.card (alphabet.carrier x))
    (outcome evidence : Atoms) (left right : List Atoms)
    (preserves : PreservesNames (left ++ right) alphabet.interpret)
    (room : ∀ x, collectionThreshold (crossPairs left right) x ≤ Fintype.card (alphabet.carrier x))
    (numerator : EventFactorization (bidirected := bidirected) alphabet.reference
      (distinct_alternative alphabet atLeastTwo) (instantiatedPredicate alphabet (outcome ++ evidence))
      (left.map (responsePredicate alphabet.interpret) :
        List (ResponseState alphabet.carrier graph → Prop)))
    (denominator : EventFactorization (bidirected := bidirected) alphabet.reference
      (distinct_alternative alphabet atLeastTwo) (instantiatedPredicate alphabet evidence)
      (right.map (responsePredicate alphabet.interpret) :
        List (ResponseState alphabet.carrier graph → Prop)))
    (factor : OccurringFactor (left ++ right))
    (survives :
      let symbol := Quotient.mk (factorSetoid (left ++ right)) factor
      symbol ∈ leftLabels left right - rightLabels left right ∨
        symbol ∈ rightLabels left right - leftLabels left right)
    (identifiable : ConditionalIdentifiable alphabet experiments bidirected outcome evidence) :
    FactorIdentifiable alphabet experiments bidirected factor.val := by
  dsimp only at survives
  let leftPredicates : Multiset (ResponseState alphabet.carrier graph → Prop) :=
    left.map (responsePredicate alphabet.interpret)
  let rightPredicates : Multiset (ResponseState alphabet.carrier graph → Prop) :=
    right.map (responsePredicate alphabet.interpret)
  have criterion := named_conditional_iff_after_cancelling_predicates alphabet experiments bidirected
    symmetric atLeastTwo outcome evidence leftPredicates rightPredicates numerator denominator
  let tested := criterion.1.mp identifiable
  let symbol := Quotient.mk (factorSetoid (left ++ right)) factor
  have transfer := interpreted_residual_membership left right alphabet.interpret preserves room symbol
  dsimp only at transfer
  have meaning := interpret_label (left ++ right) alphabet.interpret preserves factor.val factor.property
  rw [show symbol = Quotient.mk (factorSetoid (left ++ right)) factor from rfl, meaning] at transfer
  apply (factor_identifiable_iff_predicate alphabet experiments bidirected factor.val).mpr
  rcases survives with leftSide | rightSide
  · exact tested.1 _ (member_sub_irrel (transfer.1 leftSide))
  · exact tested.2 _ (member_sub_irrel (transfer.2 rightSide))

#print axioms local_factor_of_symbolic_residual

end
end CtfLean.UniformNecessityExplicit
