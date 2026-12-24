import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.UniformEvidenceReduction
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.FixedDomainEventCancellation

/-! Apply fixed-domain cancellation directly to an interpretation of the
symbolic terms, using enumerations constructed from the actual alphabet. -/

namespace CtfLean.NamedLocalCriterion

open WorldTerms FiniteExogenous SourceCoordinates ComparisonCongruence
open TermRatioSemantics UniformEvidenceReduction FixedDomainEventCancellation CompletedRatioCriterion

variable {V : Type} {Name : V → Type} {graph : Graph V} {bidirected : V → V → Prop}
variable {Experiment : Type}

def instantiatedPredicate (alphabet : NamedAlphabet Name) (atoms : List (TermAtom Name graph)) :
    ResponseState alphabet.carrier graph → Prop :=
  tableEvent (atoms.map (renameAtom alphabet.interpret))

theorem factor_identifiable_iff_predicate (alphabet : NamedAlphabet Name)
    (experimentNodes : Experiment → List V) (bidirected : V → V → Prop)
    (atoms : List (TermAtom Name graph)) :
    FactorIdentifiable alphabet experimentNodes bidirected atoms ↔
      probabilityIdentifiable (bidirected := bidirected) experimentNodes (instantiatedPredicate alphabet atoms) := by
  unfold FactorIdentifiable probabilityIdentifiable
  simp only [instantiatedPredicate, termProbability_eq_table_event_mass]
  rfl

theorem conditional_identifiable_iff_predicate (alphabet : NamedAlphabet Name)
    (experimentNodes : Experiment → List V) (bidirected : V → V → Prop)
    (outcome evidence : List (TermAtom Name graph)) :
    ConditionalIdentifiable alphabet experimentNodes bidirected outcome evidence ↔
      conditionalIdentifiable (bidirected := bidirected) experimentNodes (instantiatedPredicate alphabet outcome)
        (instantiatedPredicate alphabet evidence) := by
  have joint : instantiatedPredicate alphabet (outcome ++ evidence) =
      fun tables => instantiatedPredicate alphabet outcome tables ∧ instantiatedPredicate alphabet evidence tables := by
    funext table
    apply propext
    simp only [instantiatedPredicate, List.map_append, tableEvent_append]
  unfold ConditionalIdentifiable conditionalIdentifiable
  change (CtfLean.Identifiable (RealWeights.supplied experimentNodes)
    (fun m => 0 < termProbability m (evidence.map (renameAtom alphabet.interpret)))
    (fun m => termProbability m ((outcome ++ evidence).map (renameAtom alphabet.interpret)) /
      termProbability m (evidence.map (renameAtom alphabet.interpret)))) ↔ _
  simp only [termProbability_eq_table_event_mass]
  change (CtfLean.Identifiable (RealWeights.supplied experimentNodes)
    (fun m => 0 < responseProbability m (instantiatedPredicate alphabet evidence))
    (fun m => responseProbability m (instantiatedPredicate alphabet (outcome ++ evidence)) /
      responseProbability m (instantiatedPredicate alphabet evidence))) ↔ _
  rw [joint]

variable [Fintype V]

theorem finite_enumerated (X : Type) [Fintype X] : Enumerated X :=
  ⟨Finset.univ.toList, fun x => Finset.mem_toList.mpr (Finset.mem_univ x)⟩

@[instance_reducible] noncomputable def responseTableFintype (alphabet : NamedAlphabet Name) (v : V) :
    Fintype (ResponseTable alphabet.carrier graph v) := by
  classical
  let enumeration := response_table_finite (graph := graph) (finite_enumerated V)
    (fun x => finite_enumerated (alphabet.carrier x)) alphabet.reference v
  exact Fintype.ofList (Classical.choose enumeration) (Classical.choose_spec enumeration)

noncomputable def referenceValues (alphabet : NamedAlphabet Name) : ReferenceValues alphabet.carrier := by
  classical
  refine ⟨alphabet.reference, fun v => (Finset.univ.erase (alphabet.reference v)).toList, ?_, ?_, ?_⟩
  · intro v
    exact Finset.nodup_toList _
  · intro v
    simp
  · intro v a different
    simp [different]

omit [Fintype V] in
theorem distinct_alternative (alphabet : NamedAlphabet Name)
    (atLeastTwo : ∀ v, 1 < Fintype.card (alphabet.carrier v)) (v : V) (a : alphabet.carrier v) :
    ∃ b : alphabet.carrier v, b ≠ a := by
  classical
  by_contra noAlternative
  have allSame (b : alphabet.carrier v) : b = a := Classical.byContradiction fun different =>
    noAlternative ⟨b, different⟩
  let _ : Subsingleton (alphabet.carrier v) := ⟨fun b c => (allSame b).trans (allSame c).symm⟩
  exact (not_lt_of_ge (Fintype.card_le_one_iff_subsingleton.mpr inferInstance)) (atLeastTwo v)

noncomputable section
open Classical

set_option maxHeartbeats 800000 in
theorem named_conditional_iff_after_cancelling_predicates
    [DecidableEq V]
    (alphabet : NamedAlphabet Name)
    [∀ v, DecidableEq (alphabet.carrier v)] [∀ v, Fintype (ResponseTable alphabet.carrier graph v)]
    [∀ v, DecidableEq (ResponseTable alphabet.carrier graph v)]
    (experimentNodes : Experiment → List V)
    (bidirected : V → V → Prop) (symmetric : ∀ x y, bidirected x y → bidirected y x)
    (atLeastTwo : ∀ v, 1 < Fintype.card (alphabet.carrier v))
    (outcome evidence : List (TermAtom Name graph))
    (left right : Multiset (ResponseState alphabet.carrier graph → Prop))
    (numeratorFactors : EventFactorization (bidirected := bidirected) alphabet.reference
      (distinct_alternative alphabet atLeastTwo) (instantiatedPredicate alphabet (outcome ++ evidence)) left)
    (denominatorFactors : EventFactorization (bidirected := bidirected) alphabet.reference
      (distinct_alternative alphabet atLeastTwo) (instantiatedPredicate alphabet evidence) right) :
    (ConditionalIdentifiable alphabet experimentNodes bidirected outcome evidence ↔
      (∀ factor ∈ left - right, probabilityIdentifiable (bidirected := bidirected) experimentNodes factor) ∧
      (∀ factor ∈ right - left, probabilityIdentifiable (bidirected := bidirected) experimentNodes factor)) ∧
    (¬ ConditionalIdentifiable alphabet experimentNodes bidirected outcome evidence →
      finiteCounterpair (bidirected := bidirected) experimentNodes
        (instantiatedPredicate alphabet outcome) (instantiatedPredicate alphabet evidence)) := by
  classical
  have joint : instantiatedPredicate alphabet (outcome ++ evidence) =
      fun tables => instantiatedPredicate alphabet outcome tables ∧ instantiatedPredicate alphabet evidence tables := by
    funext table
    apply propext
    simp only [instantiatedPredicate, List.map_append, tableEvent_append]
  have factoredJoint : EventFactorization (bidirected := bidirected) alphabet.reference
      (distinct_alternative alphabet atLeastTwo)
      (fun tables => instantiatedPredicate alphabet outcome tables ∧ instantiatedPredicate alphabet evidence tables)
      left := joint ▸ numeratorFactors
  have bridge := conditional_identifiable_iff_predicate alphabet experimentNodes bidirected outcome evidence
  have localCriterion := conditional_identifiable_iff_after_cancelling_event_factors
    experimentNodes (finite_enumerated V)
    (referenceValues alphabet) (distinct_alternative alphabet atLeastTwo) symmetric atLeastTwo
    (instantiatedPredicate alphabet outcome) (instantiatedPredicate alphabet evidence)
    left right factoredJoint denominatorFactors
  exact ⟨bridge.trans localCriterion.1, fun fails => localCriterion.2 (fun h => fails (bridge.mpr h))⟩

#print axioms factor_identifiable_iff_predicate
#print axioms named_conditional_iff_after_cancelling_predicates

end
end CtfLean.NamedLocalCriterion
