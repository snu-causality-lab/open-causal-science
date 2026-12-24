import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGPrincipalIdealBoundary
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGOrdinaryBoundaryRemoval
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGSemanticBucketOrder

/-! For each actual principal ideal, the entire graph-side boundary
extraction schedule exists in the original PAG. -/

namespace CtfLean.PAGActualPrincipalBoundaryPath

open BowDownward LatentProjection FiniteExogenous
open PAGSemanticCircleBuckets PAGSemanticBucketOrder PAGPrincipalIdealBoundary
open PAGOrdinaryBoundaryRemoval PAGPrincipalIdealWeights PAGPrecedenceComponents
open InvariantMarkBalance SaturatedArrowheadCompleteness P1FromOrientationSupport OrientationRuleSaturation

variable {V : Type} [Finite V] {reference : Diagram V}

noncomputable def principalTarget (reference : Diagram V) (retained : Finset V)
    (p : Component reference (· ∈ retained)) : Finset V :=
  @Finset.filter V (vertices reference (· ∈ retained) (principal p)) (fun _ => Classical.propDecidable _) retained

theorem mem_principalTarget {retained : Finset V} {p : Component reference (· ∈ retained)} {x : V} :
    x ∈ principalTarget reference retained p ↔
      vertices reference (· ∈ retained) (principal p) x := by
  have view := @Finset.mem_filter V (vertices reference (· ∈ retained) (principal p))
    (fun _ => Classical.propDecidable _) retained x
  exact view.trans ⟨And.right,fun h => ⟨h.1,h⟩⟩

/-- The target here is the actual quotient's principal ideal.
Every removal uses the original visibility test. -/
theorem actual_principal_ideal_has_boundary_removal_schedule [DecidableEq V]
    (valid : BaseMAG reference) (finite : Enumerated V)
    (retained : Finset V) (retainBuckets : IsWhole (bucketOf reference) retained)
    (p : Component reference (· ∈ retained)) :
    BucketRemovalPath reference (bucketOf reference) (principalTarget reference retained p) retained := by
  classical
  have balance := invariant_head_balance_of_orientation_support valid finite
    (exhausted_arrowhead_completeness_supplies_orientation_support valid finite
      (finite_MAG_exhausted_arrowhead_complete valid finite))
  have marks := semantic_buckets_have_exact_circle_adjacencies valid balance
  have conn := semantic_bucket_connected reference
  obtain ⟨whole,noInvisible⟩ := principal_ideal_satisfies_boundary_extraction p marks conn retainBuckets
  obtain ⟨rank,ptOrder⟩ := actual_circle_buckets_have_topological_order reference valid finite
  exact boundary_extraction_has_bucket_removal_path rank ptOrder
    (fun _ there => (mem_principalTarget.mp there).1)
    (fun x y hx same => mem_principalTarget.mpr (whole x y (mem_principalTarget.mp hx) same))
    (fun u inU outside v inV => noInvisible u v inU
      (fun has => outside (mem_principalTarget.mpr has)) (mem_principalTarget.mp inV))

#print axioms actual_principal_ideal_has_boundary_removal_schedule

end CtfLean.PAGActualPrincipalBoundaryPath
