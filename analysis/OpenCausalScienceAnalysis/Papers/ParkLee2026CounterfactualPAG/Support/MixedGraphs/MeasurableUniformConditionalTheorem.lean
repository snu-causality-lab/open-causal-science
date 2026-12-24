import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.UniformConditionalTheorem
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.MeasurableUniformEvidence

/-! The graph-uniform criterion over positive measurable SCMs. -/

namespace CtfLean.UniformConditionalTheorem

open WorldTerms Congruence UniformEvidenceReduction NamedLocalCriterion SymbolicFactorCancellation

variable {V : Type} [Fintype V] [DecidableEq V]
variable {Name : V → Type} [∀ v, Fintype (Name v)] {graph : Graph V} {Experiment : Type}

local notation "Atoms" => List (TermAtom Name graph)

noncomputable section
open Classical

def EveryMeasurableResidualFactorIdentifiable (experimentNodes : Experiment → List V)
    (bidirected : V → V → Prop) (left right : List Atoms) : Prop :=
  ∀ factor : OccurringFactor (left ++ right),
    let symbol := Quotient.mk (factorSetoid (left ++ right)) factor
    symbol ∈ leftLabels left right - rightLabels left right ∨
      symbol ∈ rightLabels left right - leftLabels left right →
      UniformMeasurableFactorIdentifiable experimentNodes bidirected factor.val

theorem graph_uniform_measurable_conditional_reduction
    (experimentNodes : Experiment → List V) (bidirected : V → V → Prop)
    (symmetric : ∀ x y, bidirected x y → bidirected y x)
    (outcome evidence : Atoms) (jointConsistent : ¬ Inconsistent (outcome ++ evidence))
    (evidenceConsistent : ¬ Inconsistent evidence) :
    UniformMeasurableConditionalIdentifiable experimentNodes bidirected outcome evidence ↔
      EveryMeasurableResidualFactorIdentifiable experimentNodes bidirected
        (factorsOf bidirected (outcome ++ evidence)) (factorsOf bidirected evidence) := by
  let left := factorsOf bidirected (outcome ++ evidence)
  let right := factorsOf bidirected evidence
  let survives (factor : OccurringFactor (left ++ right)) : Prop :=
    let symbol := Quotient.mk (factorSetoid (left ++ right)) factor
    symbol ∈ leftLabels left right - rightLabels left right ∨
      symbol ∈ rightLabels left right - leftLabels left right
  exact (uniform_conditional_identifiable_iff_measurable (finite_enumerated V)
    experimentNodes bidirected outcome evidence).symm.trans
    ((graph_uniform_conditional_reduction experimentNodes bidirected symmetric outcome evidence
      jointConsistent evidenceConsistent).trans
      (uniform_factor_family_identifiable_iff_measurable (finite_enumerated V)
        experimentNodes bidirected Subtype.val survives))

#print axioms graph_uniform_measurable_conditional_reduction

end
end CtfLean.UniformConditionalTheorem
