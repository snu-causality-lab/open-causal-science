import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CompletedRatioCriterion
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.TermRatioSemantics

namespace CtfLean.FixedDomainTermCriterion

open WorldTerms FiniteExogenous CompleteMomentLabels
open SourceCoordinates CompleteControlledCoordinates
open CompletedRatioCriterion TermRatioSemantics

variable {V : Type} [Fintype V] [DecidableEq V] {Experiment : Type}
variable {Value : V → Type} {graph : WorldTerms.Graph V} {bidirected : V → V → Prop}
variable [∀ v, Fintype (Value v)] [∀ v, DecidableEq (Value v)]
variable [∀ v, Fintype (ResponseTable Value graph v)]
variable [∀ v, DecidableEq (ResponseTable Value graph v)]

theorem fixed_domain_conditional_term_query_reduced
    (experimentNodes : Experiment → List V) (vertices : Enumerated V)
    (reference : ReferenceValues Value)
    (different : ∀ v, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (symmetric : ∀ v w, bidirected v w → bidirected w v)
    (at_least_two : ∀ v, 1 < Fintype.card (Value v))
    (outcome evidence : List (TermAtom Value graph))
    (nonempty : ∃ tables, tableEvent (outcome ++ evidence) tables) :
    ∃ common numerator denominator :
        MvPolynomial (CompleteKey (admissible := Connected bidirected) (graph := graph) reference.reference) ℝ,
      fullEventPolynomial (bidirected := bidirected) reference.reference different
          (tableEvent (outcome ++ evidence)) = common * numerator ∧
      fullEventPolynomial (bidirected := bidirected) reference.reference different
          (tableEvent evidence) = common * denominator ∧ IsRelPrime numerator denominator ∧
      (CtfLean.Identifiable (RealWeights.supplied experimentNodes)
        (fun (m : RealWeights.PositiveModel.{0, 0} Value graph bidirected) =>
          0 < termProbability m evidence)
        (fun m => termProbability m (outcome ++ evidence) / termProbability m evidence) ↔
        (∀ i ∈ numerator.vars, IsAvailable experimentNodes reference.reference i) ∧
        (∀ i ∈ denominator.vars, IsAvailable experimentNodes reference.reference i)) := by
  have joint : (fun tables => tableEvent outcome tables ∧ tableEvent evidence tables) =
      tableEvent (outcome ++ evidence) :=
    funext fun tables => propext (tableEvent_append outcome evidence tables).symm
  have supported : ∃ tables, tableEvent outcome tables ∧ tableEvent evidence tables := by
    rw [← joint] at nonempty
    exact nonempty
  have criterion := fixed_domain_response_ratio_reduced experimentNodes vertices reference
    different symmetric at_least_two (tableEvent outcome) (tableEvent evidence) supported
  have termEvent (m : RealWeights.PositiveModel.{0, 0} Value graph bidirected)
      (atoms : List (TermAtom Value graph)) :
      responseProbability m (tableEvent atoms) = termProbability m atoms :=
    (termProbability_eq_table_event_mass m atoms).symm
  simpa only [joint, termEvent] using criterion

#print axioms fixed_domain_conditional_term_query_reduced

end CtfLean.FixedDomainTermCriterion
