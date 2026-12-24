import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelBucketPcPaths

/-! Retarget the edge into a different vertex of the same bucket using
the original possible-parent, spouse, and visibility invariances. -/

namespace CtfLean.PAGParallelPcBucketTransfer

open BowDownward LatentProjection MSeparation LoyalMAGCompletion LoyalHeadSaturatedPaths
open InvariantMarkBalance PAGVisibleColliderTransfer PAGRootedCompletion SelectedBucketInvisibleArrow
open PAGParallelPrefixPc PAGParallelBucketPcPaths PAGStandardAugmentation PAGParallelActiveRoutes

variable {V Bucket : Type} {reference : Diagram V} {bucket : V → Bucket}

private theorem adj_reverse {p x : V} (edge : GraphAdj reference p x) : GraphAdj reference x p := by
  rcases edge with arrow | back | spouses
  · exact .inr (.inl arrow)
  · exact .inl back
  · exact .inr (.inr (spouses.elim Or.inr Or.inl))

private theorem heading_excludes_visible_reverse (refMAG : BaseMAG reference) {p x : V}
    (head : InvariantHead reference p x) : ¬ InvariantVisibility reference x p := by
  intro visible
  have reflexive : MarkovEquivalent reference reference := fun _ _ _ _ _ _ => Iff.rfl
  have directed := visible.1 reference refMAG reflexive
  rcases head reference refMAG reflexive with opposite | spouses
  · exact refMAG.acyclic x p directed (.tail (.refl _) opposite)
  · exact (refMAG.ancestral p x spouses).2 (.tail (.refl _) directed)

def UniformIncomingVisibility (reference : Diagram V) (bucket : V → Bucket) : Prop :=
  ∀ p x y, bucket p ≠ bucket x → bucket x = bucket y →
    possibleParent reference p x → (InvariantVisibility reference p x ↔ InvariantVisibility reference p y)

theorem uniform_pc_heads_of_bucket_invariances (refMAG : BaseMAG reference)
    (membership : BucketMarks reference bucket)
    (uniformIncoming : UniformIncoming bucket (possibleParent reference))
    (uniformSpouses : UniformOutsideSpouses bucket (headSaturated reference))
    (uniformVisibility : UniformIncomingVisibility reference bucket) :
    UniformPcHead reference bucket := by
  classical
  intro p x y mark outside same edge
  by_cases both : InvariantHead reference x p
  · have spouse : Spouses (headSaturated reference) p x := .inl ⟨edge.1, edge.2.2.2.2 rfl, both⟩
    have newSpouse := uniformSpouses p x y outside same spouse
    have heads : GraphAdj reference p y ∧ InvariantHead reference p y ∧ InvariantHead reference y p := by
      rcases newSpouse with left | right
      · exact left
      · exact ⟨adj_reverse right.1, right.2.2, right.2.1⟩
    exact ⟨heads.1, heading_excludes_visible_reverse refMAG heads.2.2,
      heading_excludes_visible_reverse refMAG heads.2.1, fun _ => heads.2.2, fun _ => heads.2.1⟩
  · have parent : possibleParent reference p x := ⟨edge.1, both⟩
    have moved := uniformIncoming p x y outside same parent
    have stillOutside : bucket p ≠ bucket y := fun joined => outside (joined.trans same.symm)
    have head : InvariantHead reference p y := by
      apply Classical.byContradiction
      intro none
      exact stillOutside ((membership p y moved.1).mpr ⟨none, moved.2⟩)
    exact ⟨moved.1, fun visible => edge.2.1 ((uniformVisibility p x y outside same parent).mpr visible),
      heading_excludes_visible_reverse refMAG head,
      fun need => (both (edge.2.2.2.1 need)).elim, fun _ => head⟩

#print axioms uniform_pc_heads_of_bucket_invariances

end CtfLean.PAGParallelPcBucketTransfer
