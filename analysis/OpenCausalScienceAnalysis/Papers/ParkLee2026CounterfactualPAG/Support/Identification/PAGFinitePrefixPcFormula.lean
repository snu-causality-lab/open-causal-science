import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGSemanticCircleBuckets

/-! The finite actual PAG class discharges the remaining district-cover
premise of the exact original one-call formula. -/

namespace CtfLean.PAGFinitePrefixPcFormula

open BowDownward LatentProjection MaximalProjectionCompletion MSeparation
open LEGMarkSelection LEGResponseRepresentation LoyalMAGCompletion PAGRootedCompletion
open PAGVisibleColliderTransfer AridInducingPaths NestedIntrinsicClosure
open WorldTerms KernelSemantics FiniteExogenous KernelFactorization
open PAGParallelAncestry PAGParallelSharedBlocks PAGParallelContextEvent
open PAGParallelPrefixMarginals PAGParallelContextRatios PAGParallelOneCallEvent
open PAGKernelNormalization PAGAncestralMarginal SinkKernels PAGParallelFormula

open PAGParallelPrefixPc PAGSemanticCircleBuckets

variable {V : Type} {Value : V → Type} {State : Type} {graph : WorldTerms.Graph V}
variable [DecidableEq V] [∀ v, Fintype (Value v)] {k : Nat} {B : V → Type}

set_option maxHeartbeats 1500000 in
/-- The positive Step 3 formula for the finite actual PAG class. -/
theorem one_call_formula_of_finite_step3
    (query : ParallelQuery Value k) {reference actual mag : Diagram V}
    (refMAG : BaseMAG reference) (finite : FiniteExogenous.Enumerated V)
    (targetMAG : BaseMAG mag) (equiv : MarkovEquivalent reference mag)
    (compatible : CompatibleWith mag actual)
    (blocks : Blocks query.plan B) (stable : StableSignatures blocks (possibleParent reference))
    (parents : ∀ p x, graph.parent p x ↔ actual.directed p x)
    (retained : Finset V)
    (representatives : RetainedRepresentatives query blocks (possibleParent reference) retained)
    (bucketIndex : V → Nat) (count : Nat) (complete : ∀ x ∈ retained, bucketIndex x < count)
    (topological : ∀ p x, p ∈ retained → x ∈ retained → actual.directed p x →
      bucketIndex p ≤ bucketIndex x)
    (model : LocalModel Value State graph) (law : FiniteLaw State ℝ)
    (independence : ∀ left right, Nonadjacent (Spouses actual) left right →
      Independent (mass law) (model.stateBlock left) (model.stateBlock right))
    (positive : ∀ row, 0 < observedMass model.toModel law row)
    (recovered : Valuation Value → ℝ) (oneKernel : recovered = kernelMass model.toModel law (· ∈ retained))
    (excluded : query.treatment ∉ retained) (level : V → Value query.treatment)
    (hardLabelMatches : ∀ x hx, graph.parent query.treatment x →
      level x = PAGParallelRefinement.hardLabel query (representatives.representative x hx).val)
    (accepts : PrefixPcAccepts reference retained bucketIndex count query.treatment level)
    (row : Valuation Value) :
    marginalOver (retained.erase query.outcome)
        (parallelProduct retained bucketIndex recovered count query.treatment
          (prefixTreatmentLevel reference retained bucketIndex query.treatment level query.hardReceiving))
        (setValue row query.outcome query.outcomeValue) =
      mass law (fun state => worldEventHolds (runWorld (runHard model.toModel state) query.plan) [query.atom]) := by
  exact one_call_formula_of_step3 query refMAG targetMAG equiv compatible
    (finite_actual_class_districts_in_original_pc refMAG finite) blocks stable parents retained
    representatives bucketIndex count complete topological model law independence positive recovered
    oneKernel excluded level hardLabelMatches accepts row

#print axioms one_call_formula_of_finite_step3

end CtfLean.PAGFinitePrefixPcFormula
