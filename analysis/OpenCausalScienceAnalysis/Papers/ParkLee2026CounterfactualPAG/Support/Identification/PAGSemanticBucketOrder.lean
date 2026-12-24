import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGSemanticCircleBuckets

/-! The original circle buckets of a finite PAG have a partial
topological order. Rank each bucket by its first vertex in any
standard MAG completion, using uniform external possible parents. -/

namespace CtfLean.PAGSemanticBucketOrder

open BowDownward LatentProjection MaximalProjectionCompletion MSeparation
open LoyalMAGCompletion LoyalHeadSaturatedPaths InvariantMarkBalance
open SaturatedArrowheadCompleteness P1FromOrientationSupport OrientationRuleSaturation
open FiniteExogenous IntrinsicSinks LEGRanking
open PAGParallelAncestry PAGParallelOrientedRows PAGParallelActiveRoutes PAGRootedCompletion
open PAGSemanticCircleBuckets

open private CircleAdj valid_standard_orientation_exists from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGSemanticCircleBuckets

variable {V : Type} (reference : Diagram V)

theorem semantic_bucket_connected : BucketConnected (bucketOf reference) (possibleParent reference) := by
  intro a b same
  have route : Walk (CircleAdj reference) a b := Quotient.exact same
  have lift {u : V} (steps : Walk (CircleAdj reference) a u) :
      ReachWithin (possibleParent reference) (fun x => bucketOf reference x = bucketOf reference a) a u := by
    induction steps with
    | refl => exact .refl rfl
    | @tail prev last prior edge ih =>
      have along : Walk (CircleAdj reference) a last := .tail prior edge
      exact ih.tail ⟨edge.1, edge.2.2⟩ (Quotient.sound along).symm
  exact lift route

private theorem has_ranked_bucket_vertex (rank : V → Nat) (bucket : Quotient (circleSetoid reference)) :
    ∃ n : Nat, ∃ x, bucketOf reference x = bucket ∧ rank x = n := by
  induction bucket using Quotient.inductionOn with
  | _ x => exact ⟨rank x, x, rfl, rfl⟩

noncomputable def rankBucket (rank : V → Nat) (bucket : Quotient (circleSetoid reference)) : Nat := by
  classical
  exact Nat.find (has_ranked_bucket_vertex reference rank bucket)

theorem actual_circle_buckets_have_topological_order (valid : BaseMAG reference) (finite : Enumerated V) :
    ∃ rank : Quotient (circleSetoid reference) → Nat, ∀ p x, possibleParent reference p x →
      bucketOf reference p ≠ bucketOf reference x → rank (bucketOf reference p) < rank (bucketOf reference x) := by
  classical
  have balance := invariant_head_balance_of_orientation_support valid finite
    (exhausted_arrowhead_completeness_supplies_orientation_support valid finite
      (finite_MAG_exhausted_arrowhead_complete valid finite))
  have membership := semantic_buckets_have_exact_circle_adjacencies valid balance
  have incoming := semantic_buckets_have_uniform_external_possible_parents valid finite balance
  obtain ⟨circles, standard, _⟩ := valid_standard_orientation_exists valid finite balance
  obtain ⟨rank, increasing⟩ := finite_acyclic_has_ranking finite (completeWith reference circles)
    (fun {_ _} => standard.acyclic _ _)
  refine ⟨rankBucket reference rank, ?_⟩
  intro p x possible outside
  obtain ⟨representative, same, minimum⟩ := Nat.find_spec
    (has_ranked_bucket_vertex reference rank (bucketOf reference x))
  have staysOutside : bucketOf reference p ≠ bucketOf reference representative := fun sameP =>
    outside (sameP.trans same)
  have aligned := incoming p x representative outside same.symm possible
  have arrow : (completeWith reference circles).directed p representative := by
    refine ⟨aligned.1, .inl ⟨?_, aligned.2⟩⟩
    exact Classical.byContradiction (fun absent => staysOutside
      ((membership p representative aligned.1).mpr ⟨absent, aligned.2⟩))
  have lower : rankBucket reference rank (bucketOf reference p) ≤ rank p :=
    Nat.find_min' (has_ranked_bucket_vertex reference rank (bucketOf reference p)) ⟨p, rfl, rfl⟩
  have above : rank p < rank representative := increasing arrow
  change rank representative = rankBucket reference rank (bucketOf reference x) at minimum
  rw [minimum] at above
  exact lt_of_le_of_lt lower above

#print axioms semantic_bucket_connected
#print axioms actual_circle_buckets_have_topological_order

end CtfLean.PAGSemanticBucketOrder
