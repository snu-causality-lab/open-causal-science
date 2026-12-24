import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.NamedLocalCriterion
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.NamedCompletedEventFactors
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.SymbolicCrossCancellation

/-! Graph-uniform sufficiency over every name-preserving alphabet. -/

namespace CtfLean.UniformConditionalTheorem

open WorldTerms FiniteExogenous Congruence ComparisonCongruence ComparisonEquivalence
open TaggedAlphabet NormalizedComponentAtoms NormalizedEventFactorization
open RenamedFactorProduct TermRatioSemantics UniformEvidenceReduction NamedLocalCriterion
open SymbolicFactorCancellation ComparisonResponsePredicates
open NormalizedFactorCancellation FixedDomainEventCancellation CompletedRatioCriterion
open NamedNormalizedEventFactors NamedCompletedEventFactors
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {Name : V → Type} {graph : Graph V}
variable {Experiment : Type}

local notation "Atoms" => List (TermAtom Name graph)

noncomputable def factorsOf (bidirected : V → V → Prop) (atoms : Atoms) : List Atoms :=
  (mergedComponents atoms bidirected).parts.toList.map fun block => blockAtoms atoms (· ∈ block)

noncomputable section
open Classical

theorem predicates_of_factors (bidirected : V → V → Prop)
    (atoms : Atoms) (alphabet : NamedAlphabet Name) :
    ((factorsOf bidirected atoms).map (responsePredicate alphabet.interpret) :
      Multiset (ResponseState alphabet.carrier graph → Prop)) =
      (mergedComponents atoms bidirected).parts.val.map
        (fun block => tableEvent (instantiatedBlock atoms alphabet.interpret block)) := by
  simp only [factorsOf, List.map_map, ← Multiset.map_coe, Finset.toList, Multiset.coe_toList,
    Function.comp_def, instantiatedBlock]
  rfl

private theorem factor_product_on_alphabet (bidirected : V → V → Prop)
    (symmetric : ∀ x y, bidirected x y → bidirected y x)
    (atoms : Atoms) (consistent : ¬ Inconsistent atoms) (alphabet : NamedAlphabet Name)
    (model : RealWeights.PositiveModel.{0, 0} alphabet.carrier graph bidirected) :
    termProbability model (atoms.map (renameAtom alphabet.interpret)) =
      factorProduct (responseProbability model)
        ((factorsOf bidirected atoms).map (responsePredicate alphabet.interpret) :
          Multiset (ResponseState alphabet.carrier graph → Prop)) := by
  rw [predicates_of_factors]
  simpa only [factorProduct, Multiset.map_map, Function.comp_def, responseProbability,
    instantiatedBlock, ← termProbability_eq_table_event_mass, Finset.prod] using
    renamed_factor_probability_product atoms alphabet.interpret bidirected alphabet.reference
      consistent symmetric model

private theorem factor_product_labels {Label Predicate : Type} (read : Label → Predicate)
    (probability : Predicate → ℝ) (symbols : Multiset Label) (actual : Multiset Predicate)
    (interpretation : symbols.map read = actual) :
    factorProduct probability actual = factorProduct (probability ∘ read) symbols := by
  rw [← interpretation]
  simp only [factorProduct, Multiset.map_map]

omit [Fintype V] [DecidableEq V] in
theorem globally_preserves_collection (alphabet : NamedAlphabet Name)
    (preserved : NamesPreserved alphabet) (factors : List Atoms) :
    PreservesNames factors alphabet.interpret :=
  fun x _ _ _ _ same => preserved x same

variable [∀ v, Fintype (Name v)]

def EveryResidualFactorIdentifiable (experimentNodes : Experiment → List V)
    (bidirected : V → V → Prop) (left right : List Atoms) : Prop :=
  ∀ factor : OccurringFactor (left ++ right),
    let symbol := Quotient.mk (factorSetoid (left ++ right)) factor
    symbol ∈ leftLabels left right - rightLabels left right ∨
      symbol ∈ rightLabels left right - leftLabels left right →
      UniformFactorIdentifiable experimentNodes bidirected factor.val

theorem graph_uniform_conditional_sufficient
    (experimentNodes : Experiment → List V) (bidirected : V → V → Prop)
    (symmetric : ∀ x y, bidirected x y → bidirected y x)
    (outcome evidence : Atoms) (jointConsistent : ¬ Inconsistent (outcome ++ evidence))
    (evidenceConsistent : ¬ Inconsistent evidence) :
    EveryResidualFactorIdentifiable experimentNodes bidirected
        (factorsOf bidirected (outcome ++ evidence)) (factorsOf bidirected evidence) →
      UniformConditionalIdentifiable experimentNodes bidirected outcome evidence := by
  classical
  let left := factorsOf bidirected (outcome ++ evidence)
  let right := factorsOf bidirected evidence
  let labelLeft := leftLabels left right
  let labelRight := rightLabels left right
  intro factors alphabet preserved
  let names := alphabet.interpret
  let valid := globally_preserves_collection alphabet preserved (left ++ right)
  let run := interpret (left ++ right) names valid
  let probability (m : RealWeights.PositiveModel.{0, 0} alphabet.carrier graph bidirected)
      (symbol : Label (left ++ right)) := responseProbability m (run symbol)
  have leftMaps := map_labels (left ++ right) left (fun _ => List.mem_append_left right) names valid
  have rightMaps := map_labels (left ++ right) right (fun _ => List.mem_append_right left) names valid
  apply conditional_identifiable_of_remaining_factors alphabet experimentNodes bidirected outcome evidence
    labelLeft labelRight probability
  · intro model
    exact (factor_product_on_alphabet bidirected symmetric (outcome ++ evidence) jointConsistent
      alphabet model).trans (factor_product_labels run (responseProbability model) _ _ leftMaps)
  · intro model
    exact (factor_product_on_alphabet bidirected symmetric evidence evidenceConsistent
      alphabet model).trans (factor_product_labels run (responseProbability model) _ _ rightMaps)
  · intro symbol survives
    induction symbol using Quotient.inductionOn with
    | _ factor =>
      exact (factor_identifiable_iff_predicate alphabet experimentNodes bidirected factor.val).mp
        (factors factor survives alphabet (fun v _ _ _ _ same => preserved v same))

#print axioms graph_uniform_conditional_sufficient

end
end CtfLean.UniformConditionalTheorem
