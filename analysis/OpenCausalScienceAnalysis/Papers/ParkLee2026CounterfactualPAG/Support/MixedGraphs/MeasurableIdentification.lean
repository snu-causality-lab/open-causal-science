import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.FiniteModelMeasure
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.FixedDomainTermCriterion

/-! A source-equality model pair may be tested in either representation.
This applies the finite fixed-domain theorem to general measurable SCMs. -/

namespace CtfLean.MeasurableSCMCompression

open WorldTerms FiniteExogenous KernelFactorization
open CompleteMomentLabels SourceCoordinates CompleteControlledCoordinates CompletedRatioCriterion
open TermRatioSemantics FixedDomainTermCriterion

universe v
variable {V : Type} {Value : V → Type v} {graph : Graph V}
variable {bidirected : V → V → Prop} {Experiment : Type}

/-- Any quantity and definedness condition determined by the joint response
law have identical fixed-domain identification semantics in the two classes. -/
theorem response_identifiable_iff_finite {Answer : Type*}
    (vertices : Enumerated V) (domains : ∀ x, Enumerated (Value x))
    (reference : Valuation Value) (experiments : Experiment → List V)
    (defined : EventMass (ResponseState Value graph) ℝ → Prop)
    (query : EventMass (ResponseState Value graph) ℝ → Answer) :
    CtfLean.Identifiable
        (fun m : PositiveSCM.{v, v} Value graph bidirected => m.val.supplied experiments)
        (fun m => defined m.val.responseLaw) (fun m => query m.val.responseLaw) ↔
      CtfLean.Identifiable
        (RealWeights.supplied experiments : RealWeights.PositiveModel.{v, v} Value graph bidirected → _)
        (fun m => defined (finiteResponseLaw m)) (fun m => query (finiteResponseLaw m)) := by
  constructor
  · intro identified left right leftDefined rightDefined same
    have result := identified (m₁ := ofFinite left) (m₂ := ofFinite right)
      (by simpa only [ofFinite_responseLaw] using leftDefined)
      (by simpa only [ofFinite_responseLaw] using rightDefined)
      (by simpa only [ofFinite_supplied] using same)
    simpa only [ofFinite_responseLaw] using result
  · intro identified left right leftDefined rightDefined same
    have result := identified (m₁ := compress vertices domains reference left)
      (m₂ := compress vertices domains reference right)
      (by simpa only [finiteResponseLaw, compressed_responseLaw] using leftDefined)
      (by simpa only [finiteResponseLaw, compressed_responseLaw] using rightDefined)
      (by simpa only [compressed_supplied] using same)
    simpa only [finiteResponseLaw, compressed_responseLaw] using result

section Conditional

variable {Value : V → Type}

theorem SCM.responseLaw_tableEvent (m : SCM.{0, 0} Value graph bidirected)
    (atoms : List (TermAtom Value graph)) :
    m.responseLaw (tableEvent atoms) = m.termMass atoms :=
  term_event_mass_compression m.mechanism.toModel m.eventMass atoms

theorem finiteResponseLaw_tableEvent
    (m : RealWeights.PositiveModel.{0, 0} Value graph bidirected) (atoms : List (TermAtom Value graph)) :
    finiteResponseLaw m (tableEvent atoms) = termProbability m atoms :=
  term_event_mass_compression m.mechanism.toModel (mass m.law) atoms

theorem conditional_identifiable_iff_finite (vertices : Enumerated V)
    (domains : ∀ x, Enumerated (Value x)) (reference : Valuation Value)
    (experiments : Experiment → List V) (outcome evidence : List (TermAtom Value graph)) :
    CtfLean.Identifiable
        (fun m : PositiveSCM.{0, 0} Value graph bidirected => m.val.supplied experiments)
        (fun m => 0 < m.val.termMass evidence) (fun m => m.val.conditional outcome evidence) ↔
      CtfLean.Identifiable (RealWeights.supplied experiments)
        (fun m : RealWeights.PositiveModel.{0, 0} Value graph bidirected => 0 < termProbability m evidence)
        (fun m => termProbability m (outcome ++ evidence) / termProbability m evidence) := by
  simpa only [SCM.responseLaw_tableEvent, finiteResponseLaw_tableEvent, SCM.conditional] using
    (response_identifiable_iff_finite (bidirected := bidirected) vertices domains reference experiments
      (fun law => 0 < law (tableEvent evidence))
      (fun law => law (tableEvent (outcome ++ evidence)) / law (tableEvent evidence)))

variable [Fintype V] [DecidableEq V]
variable [∀ v, Fintype (Value v)] [∀ v, DecidableEq (Value v)]
variable [∀ v, Fintype (ResponseTable Value graph v)]
variable [∀ v, DecidableEq (ResponseTable Value graph v)]

/-- The actual completed-coordinate fixed-domain criterion holds for
arbitrary measurable exogenous spaces and their native joint laws. -/
theorem fixed_domain_measurable_conditional_term_query_reduced
    (experiments : Experiment → List V) (vertices : Enumerated V)
    (reference : ReferenceValues Value)
    (different : ∀ v, ∀ a : Value v, ∃ b : Value v, b ≠ a)
    (symmetric : ∀ x y, bidirected x y → bidirected y x)
    (atLeastTwo : ∀ v, 1 < Fintype.card (Value v))
    (outcome evidence : List (TermAtom Value graph))
    (possible : ∃ tables, tableEvent (outcome ++ evidence) tables) :
    ∃ common numerator denominator :
        MvPolynomial (CompleteKey (admissible := Connected bidirected) (graph := graph) reference.reference) ℝ,
      fullEventPolynomial (bidirected := bidirected) reference.reference different
          (tableEvent (outcome ++ evidence)) = common * numerator ∧
      fullEventPolynomial (bidirected := bidirected) reference.reference different
          (tableEvent evidence) = common * denominator ∧ IsRelPrime numerator denominator ∧
      (CtfLean.Identifiable
        (fun m : PositiveSCM.{0, 0} Value graph bidirected => m.val.supplied experiments)
        (fun m => 0 < m.val.termMass evidence) (fun m => m.val.conditional outcome evidence) ↔
        (∀ i ∈ numerator.vars, IsAvailable experiments reference.reference i) ∧
        (∀ i ∈ denominator.vars, IsAvailable experiments reference.reference i)) := by
  obtain ⟨common, numerator, denominator, joint, ev, coprime, finiteCriterion⟩ :=
    fixed_domain_conditional_term_query_reduced experiments vertices reference different symmetric
      atLeastTwo outcome evidence possible
  have domains (x : V) : Enumerated (Value x) :=
    ⟨Finset.univ.toList, fun a => Finset.mem_toList.mpr (Finset.mem_univ a)⟩
  exact ⟨common, numerator, denominator, joint, ev, coprime,
    (conditional_identifiable_iff_finite vertices domains reference.reference experiments outcome
      evidence).trans finiteCriterion⟩

end Conditional

#print axioms response_identifiable_iff_finite
#print axioms conditional_identifiable_iff_finite
#print axioms fixed_domain_measurable_conditional_term_query_reduced

end CtfLean.MeasurableSCMCompression
