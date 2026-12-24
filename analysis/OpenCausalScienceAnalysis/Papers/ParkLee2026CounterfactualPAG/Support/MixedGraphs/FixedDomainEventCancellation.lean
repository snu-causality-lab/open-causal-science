import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CompletedEventFactors
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CompletedRatioWitnesses

/-! A conditional event is identifiable exactly when all of its uncancelled
event factors are individually identifiable on the fixed domain. -/

namespace CtfLean.FixedDomainEventCancellation

open WorldTerms FiniteExogenous KernelFactorization CompleteMomentLabels
open SourceCoordinates SourceTauCoordinates CompleteControlledCoordinates CompletedSCMCoordinates
open CompletedRatioCriterion CompletedEventFactors CompletedRatioWitnesses
open NormalizedFactorCancellation MvPolynomial

variable {V : Type} [Fintype V] [DecidableEq V] {Experiment : Type}
variable {Value : V → Type} {graph : Graph V} {bidirected : V → V → Prop}
variable [∀ v, Fintype (Value v)] [∀ v, DecidableEq (Value v)]
variable [∀ v, Fintype (ResponseTable Value graph v)]
variable [∀ v, DecidableEq (ResponseTable Value graph v)]

private abbrev RealSCM (values : V → Type) (g : Graph V) (bi : V → V → Prop) :=
  RealWeights.PositiveModel.{0, 0} values g bi

local notation "Event" => ResponseState Value graph → Prop
local notation "SCM" => RealSCM Value graph bidirected
local notation "Coordinate" => CompleteKey (admissible := Connected bidirected) (graph := graph)

def probabilityIdentifiable (experimentNodes : Experiment → List V) (event : Event) : Prop :=
  CtfLean.Identifiable (RealWeights.supplied experimentNodes)
    (fun (_ : SCM) => True) (fun m => responseProbability m event)

def conditionalIdentifiable (experimentNodes : Experiment → List V) (outcome evidence : Event) : Prop :=
  CtfLean.Identifiable (RealWeights.supplied experimentNodes)
    (fun (m : SCM) => 0 < responseProbability m evidence)
    (fun m => responseProbability m (fun tables => outcome tables ∧ evidence tables) /
      responseProbability m evidence)

def finiteCounterpair (experimentNodes : Experiment → List V) (outcome evidence : Event) : Prop :=
  ∃ first second : SCM,
    Nonempty (Fintype first.State) ∧ Nonempty (Fintype second.State) ∧
    FullResponseSupport first ∧ FullResponseSupport second ∧
    RealWeights.supplied experimentNodes first = RealWeights.supplied experimentNodes second ∧
    0 < responseProbability first evidence ∧ 0 < responseProbability second evidence ∧
    responseProbability first (fun tables => outcome tables ∧ evidence tables) /
        responseProbability first evidence ≠
      responseProbability second (fun tables => outcome tables ∧ evidence tables) /
        responseProbability second evidence

structure EventFactorization (reference : Valuation Value)
    (different : ∀ v, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (whole : Event) (factors : Multiset Event) : Prop where
  polynomial : fullEventPolynomial (bidirected := bidirected) reference different whole =
    factorProduct (fullEventPolynomial (bidirected := bidirected) reference different) factors
  nonempty : ∀ event ∈ factors, ∃ tables, event tables
  irreducible : ∀ event ∈ factors,
    Irreducible (fullEventPolynomial (bidirected := bidirected) reference different event)

noncomputable section
open Classical

theorem conditional_identifiable_iff_after_cancelling_event_factors
    (experimentNodes : Experiment → List V) (vertices : Enumerated V)
    (reference : ReferenceValues Value)
    (different : ∀ v, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (symmetric : ∀ v w, bidirected v w → bidirected w v)
    (at_least_two : ∀ v, 1 < Fintype.card (Value v))
    (outcome evidence : Event) (left right : Multiset Event)
    (numeratorFactors : EventFactorization (bidirected := bidirected) reference.reference different
      (fun tables => outcome tables ∧ evidence tables) left)
    (denominatorFactors : EventFactorization (bidirected := bidirected) reference.reference different
      evidence right) :
    (conditionalIdentifiable (bidirected := bidirected) experimentNodes outcome evidence ↔
      (∀ factor ∈ left - right, probabilityIdentifiable (bidirected := bidirected) experimentNodes factor) ∧
      (∀ factor ∈ right - left, probabilityIdentifiable (bidirected := bidirected) experimentNodes factor)) ∧
    (¬ conditionalIdentifiable (bidirected := bidirected) experimentNodes outcome evidence →
      finiteCounterpair (bidirected := bidirected) experimentNodes outcome evidence) := by
  classical
  let polynomial := fullEventPolynomial (graph := graph) (bidirected := bidirected) reference.reference different
  let common := factorProduct polynomial (left ∩ right)
  let numerator := factorProduct polynomial (left - right)
  let denominator := factorProduct polynomial (right - left)
  have hLeft : polynomial (fun tables => outcome tables ∧ evidence tables) = common * numerator :=
    numeratorFactors.polynomial.trans (product_inter_mul_sub polynomial left right)
  have hRight : polynomial evidence = common * denominator := by
    have eq := denominatorFactors.polynomial.trans (product_inter_mul_sub polynomial right left)
    rwa [Multiset.inter_comm right left] at eq
  have nzLeft (factor : Event) (member : factor ∈ left - right) : polynomial factor ≠ 0 :=
    (numeratorFactors.irreducible factor (Multiset.mem_of_le (Multiset.sub_le_self _ _) member)).ne_zero
  have nzRight (factor : Event) (member : factor ∈ right - left) : polynomial factor ≠ 0 :=
    (denominatorFactors.irreducible factor (Multiset.mem_of_le (Multiset.sub_le_self _ _) member)).ne_zero
  have nzNumerator : numerator ≠ 0 := factorProduct_ne_zero _ _ nzLeft
  have nzEvidence : common * denominator ≠ 0 := by
    rw [← hRight]
    intro zero
    exact factorProduct_ne_zero polynomial right
      (fun factor member => (denominatorFactors.irreducible factor member).ne_zero)
      (denominatorFactors.polynomial.symm.trans zero)
  have coprime : IsRelPrime numerator denominator :=
    relPrime_after_cancelling polynomial left right numeratorFactors.irreducible denominatorFactors.irreducible
      (fun a membership b _ related => projected_event_eq_of_associated_polynomials
        reference.reference different a b (numeratorFactors.nonempty a membership) related)
  have positive_iff_ne_zero (m : SCM) : 0 < responseProbability m evidence ↔
      responseProbability m evidence ≠ 0 :=
    ⟨ne_of_gt, fun nonzero =>
      lt_of_le_of_ne ((FiniteEventSums.finiteProbability m.law).nonnegative _) nonzero.symm⟩
  have domain : (fun (m : SCM) => responseProbability m evidence ≠ 0) =
      (fun (m : SCM) => 0 < responseProbability m evidence) :=
    funext fun m => propext (positive_iff_ne_zero m).symm
  let allowed := IsAvailable (graph := graph) (bidirected := bidirected) experimentNodes reference.reference
  have criterion : conditionalIdentifiable (bidirected := bidirected) experimentNodes outcome evidence ↔
      (∀ i ∈ numerator.vars, allowed i) ∧ (∀ i ∈ denominator.vars, allowed i) := by
    have raw := fixed_domain_response_ratio_identifiable_iff experimentNodes vertices reference different
      symmetric at_least_two outcome evidence common numerator denominator hLeft hRight nzNumerator nzEvidence
      coprime
    simpa only [domain, conditionalIdentifiable, allowed] using raw
  constructor
  · refine criterion.trans (and_congr
      (factorProduct_uses_allowed_iff polynomial _ nzLeft allowed)
      (factorProduct_uses_allowed_iff polynomial _ nzRight allowed)) |>.trans ?_
    have each (factor : Event) : (∀ i ∈ (polynomial factor).vars, allowed i) ↔
        probabilityIdentifiable (bidirected := bidirected) experimentNodes factor :=
      (response_probability_identifiable_iff experimentNodes vertices reference different
        symmetric at_least_two factor).symm
    simp only [each]
  · intro fails
    have hidden : ∃ i, ¬ allowed i ∧ (i ∈ numerator.vars ∨ i ∈ denominator.vars) := by
      by_contra none
      apply fails
      apply criterion.mpr
      constructor
      · intro i used
        exact Classical.byContradiction fun missing => none ⟨i, missing, Or.inl used⟩
      · intro i used
        exact Classical.byContradiction fun missing => none ⟨i, missing, Or.inr used⟩
    obtain ⟨i, missing, used⟩ := hidden
    have unavailable (cell : RealWeights.IntrinsicCell graph bidirected experimentNodes reference) :
        Sum.inl (cellKey cell) ≠ i :=
      fun equal => missing ((inl_cell_iff_available experimentNodes reference i).mp ⟨cell, equal⟩)
    obtain ⟨first, second, finiteFirst, finiteSecond, fullFirst, fullSecond, agrees,
        firstDefined, secondDefined, contrast⟩ :=
      full_response_support_countermodels_of_unavailable_coordinate experimentNodes vertices reference different
        symmetric at_least_two i unavailable common numerator denominator nzNumerator nzEvidence coprime used
    have translatedLeft (m : SCM) : responseProbability m (fun tables => outcome tables ∧ evidence tables) =
        eval (modelCoordinates reference.reference different m) (common * numerator) :=
      (response_probability_eq_completed_eval reference.reference different m _).trans (congrArg _ hLeft)
    have translatedRight (m : SCM) : responseProbability m evidence =
        eval (modelCoordinates reference.reference different m) (common * denominator) :=
      (response_probability_eq_completed_eval reference.reference different m _).trans (congrArg _ hRight)
    rw [← translatedLeft first, ← translatedLeft second, ← translatedRight first, ← translatedRight second]
      at contrast
    rw [← translatedRight first] at firstDefined
    rw [← translatedRight second] at secondDefined
    exact ⟨first, second, finiteFirst, finiteSecond, fullFirst, fullSecond, agrees,
      (positive_iff_ne_zero first).mpr firstDefined, (positive_iff_ne_zero second).mpr secondDefined, contrast⟩

theorem fixed_domain_conditional_reduction
    (experimentNodes : Experiment → List V) (vertices : Enumerated V)
    (reference : ReferenceValues Value)
    (different : ∀ v, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (symmetric : ∀ v w, bidirected v w → bidirected w v)
    (at_least_two : ∀ v, 1 < Fintype.card (Value v))
    (outcome evidence : Event) (jointPossible : ∃ tables, outcome tables ∧ evidence tables) :
    ∃ left right : Multiset Event,
      EventFactorization (bidirected := bidirected) reference.reference different
        (fun tables => outcome tables ∧ evidence tables) left ∧
      EventFactorization (bidirected := bidirected) reference.reference different evidence right ∧
      (conditionalIdentifiable (bidirected := bidirected) experimentNodes outcome evidence ↔
        (∀ factor ∈ left - right, probabilityIdentifiable (bidirected := bidirected) experimentNodes factor) ∧
        (∀ factor ∈ right - left, probabilityIdentifiable (bidirected := bidirected) experimentNodes factor)) ∧
      (¬ conditionalIdentifiable (bidirected := bidirected) experimentNodes outcome evidence →
        finiteCounterpair (bidirected := bidirected) experimentNodes outcome evidence) := by
  have evidencePossible : ∃ tables, evidence tables := by
    obtain ⟨tables, _, accepted⟩ := jointPossible
    exact ⟨tables, accepted⟩
  obtain ⟨left, leftEq, leftNonempty, leftIrreducible⟩ := completed_projected_event_factors
    (bidirected := bidirected) reference.reference different symmetric at_least_two _ jointPossible
  obtain ⟨right, rightEq, rightNonempty, rightIrreducible⟩ := completed_projected_event_factors
    (bidirected := bidirected) reference.reference different symmetric at_least_two evidence evidencePossible
  exact ⟨left, right, ⟨leftEq, leftNonempty, leftIrreducible⟩, ⟨rightEq, rightNonempty, rightIrreducible⟩,
    conditional_identifiable_iff_after_cancelling_event_factors experimentNodes vertices reference different
      symmetric at_least_two outcome evidence left right
      ⟨leftEq, leftNonempty, leftIrreducible⟩ ⟨rightEq, rightNonempty, rightIrreducible⟩⟩

#print axioms conditional_identifiable_iff_after_cancelling_event_factors
#print axioms fixed_domain_conditional_reduction

end
end CtfLean.FixedDomainEventCancellation
