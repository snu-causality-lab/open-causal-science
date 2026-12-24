import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.MeasurableUniformConditionalTheorem
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.SymbolicFactorCancellation

/-! Choosing a representative of a surviving factor class does not change
uniform identifiability, even if representatives use different literal sets. -/

namespace CtfLean.UniformConditionalTheorem

open WorldTerms FiniteExogenous ComparisonCongruence ComparisonEquivalence
open UniformEvidenceReduction NamedDomainEnlargement NamedLocalCriterion
open SymbolicFactorCancellation ComparisonResponsePredicates FixedDomainEventCancellation

variable {V : Type} [Fintype V] {Name : V → Type} [∀ x, Fintype (Name x)]
variable {graph : Graph V} {Experiment : Type}

local notation "Atoms" => List (TermAtom Name graph)

private theorem uniform_factor_of_equivalent
    (experiments : Experiment → List V) (bidirected : V → V → Prop) {first second : Atoms}
    (equivalent : EquivalentByClosure first second)
    (identified : UniformFactorIdentifiable experiments bidirected first) :
    UniformFactorIdentifiable experiments bidirected second := by
  classical
  intro small distinct left right _ _ supplied
  by_contra contrast
  let threshold : V → ℕ := fun _ => 0
  obtain ⟨left', right', common, different⟩ :=
    factor_counterpair_on_named_enlargement second threshold experiments small.reference small.interpret
      distinct left right supplied contrast
  let larger : NamedAlphabet Name :=
    ⟨Enlarged second threshold small.carrier, fun _ => inferInstance,
      fun v => oldEmbedding second threshold v (small.reference v),
      fun v a => expandedNames second threshold small.interpret distinct v a⟩
  have preserved : NamesPreserved larger := fun v =>
    (expandedNames second threshold small.interpret distinct v).injective
  have predicates := responsePredicate_eq_of_equivalent larger.interpret
    (fun v _ _ _ _ equal => preserved v equal) equivalent
  have firstID := (factor_identifiable_iff_predicate larger experiments bidirected first).mp
    (identified larger (fun v _ _ _ _ equal => preserved v equal))
  change probabilityIdentifiable (bidirected := bidirected) experiments
    (responsePredicate larger.interpret first) at firstID
  rw [predicates] at firstID
  have secondID := (factor_identifiable_iff_predicate larger experiments bidirected second).mpr firstID
  exact different (secondID (m₁ := left') (m₂ := right') trivial trivial common)

/-- Equivalence is transported on an alphabet preserving all symbolic names
before returning to the domains that need preserve only one factor's names. -/
theorem uniform_measurable_factor_equivalent_iff
    (experiments : Experiment → List V) (bidirected : V → V → Prop) {first second : Atoms}
    (equivalent : EquivalentByClosure first second) :
    UniformMeasurableFactorIdentifiable experiments bidirected first ↔
      UniformMeasurableFactorIdentifiable experiments bidirected second := by
  have firstBridge := uniform_factor_identifiable_iff_measurable (finite_enumerated V)
    experiments bidirected first
  have secondBridge := uniform_factor_identifiable_iff_measurable (finite_enumerated V)
    experiments bidirected second
  exact firstBridge.symm.trans ((Iff.intro (uniform_factor_of_equivalent experiments bidirected equivalent)
    (uniform_factor_of_equivalent experiments bidirected ⟨equivalent.2, equivalent.1⟩)).trans secondBridge)

noncomputable def representative (factors : List Atoms)
    (label : Label factors) : OccurringFactor factors :=
  Quotient.out label

theorem representative_has_label (factors : List Atoms) (label : Label factors) :
    Quotient.mk (factorSetoid factors) (representative factors label) = label :=
  Quotient.out_eq label

theorem equivalent_to_representative (factors : List Atoms) (factor : OccurringFactor factors) :
    EquivalentByClosure
      (representative factors (Quotient.mk (factorSetoid factors) factor)).val factor.val :=
  (label_eq_iff factors _ factor).mp (representative_has_label factors _)

#print axioms uniform_measurable_factor_equivalent_iff
#print axioms equivalent_to_representative

end CtfLean.UniformConditionalTheorem
