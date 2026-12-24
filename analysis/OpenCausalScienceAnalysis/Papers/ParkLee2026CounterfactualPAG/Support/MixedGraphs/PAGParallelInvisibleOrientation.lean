import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelActiveRoutes

/-! Preserve an invisible first possible edge in the treatment-input
branch. Within the treatment bucket the selected orientation may
change the first neighbor, but it still leaves through a circle edge. -/

namespace CtfLean.PAGParallelInvisibleOrientation

open IntrinsicSinks PAGParallelAncestry PAGBucketReachability
open PAGParallelOrientedRows PAGParallelActiveRoutes

variable {V Bucket : Type} {bucket : V → Bucket} {possible : V → V → Prop}

private theorem internal_prefix_or_exit {s v t : V} (same : bucket v = bucket s)
    (first : possible s v) (suffix : ReachWithin possible (· ≠ s) v t) :
    ∃ w, w ≠ s ∧ ReachWithin possible (fun x => bucket x = bucket s) s w ∧
      (w = t ∨ ImmediateExit bucket possible (· ≠ s) w t) := by
  classical
  have initial : ReachWithin possible (fun x => bucket x = bucket s) s v :=
    (ReachWithin.refl (allowed := fun x => bucket x = bucket s) rfl).tail first same
  obtain ⟨start, walk⟩ := suffix
  induction walk with
  | refl => exact ⟨v, start, initial, .inl rfl⟩
  | @tail previous last earlier edge ih =>
    obtain ⟨w, unequal, part, sameStop | exited⟩ := ih
    · subst w
      by_cases sameBucket : bucket last = bucket s
      · exact ⟨last, edge.2, part.tail edge.1 sameBucket, .inl rfl⟩
      · exact ⟨previous, unequal, part, .inr ⟨unequal, last,
          fun equal => sameBucket (equal.symm.trans part.target), edge.1, ReachWithin.refl edge.2⟩⟩
    · obtain ⟨keep, entry, crossed, exitEdge, onward⟩ := exited
      exact ⟨w, unequal, part, .inr ⟨keep, entry, crossed, exitEdge, onward.tail edge.1 edge.2⟩⟩

private theorem selected_first_edge_from_circle {graph : WorldTerms.Graph V} {selected : V → Prop}
    (orientation : BucketOrientation bucket possible graph.parent selected)
    {s v t : V} (chosen : selected s) (same : bucket v = bucket s)
    (first : possible s v) (suffix : ReachWithin possible (· ≠ s) v t) :
    ∃ z, bucket z = bucket s ∧ graph.parent s z ∧ ReachWithin graph.parent (· ≠ s) z t := by
  obtain ⟨w, unequal, inside, after⟩ := internal_prefix_or_exit same first suffix
  have oriented := reaches_inside_source_bucket orientation chosen
    (inside.weaken (wider := fun x => True ∧ bucket x = bucket s) (fun _ h => ⟨trivial, h⟩))
  obtain ⟨z, initial, remaining⟩ := (first_edge oriented.2).resolve_left unequal.symm
  have segment : ReachWithin graph.parent (fun x => True ∧ bucket x = bucket s) z w :=
    ⟨initial.2, remaining⟩
  have toExit : ReachWithin graph.parent (· ≠ s) z w :=
    (reach_after_rank (graph.parentBefore initial.1) segment).weaken (fun _ h => h.2)
  have beyond : ReachWithin graph.parent (· ≠ s) w t := by
    rcases after with rfl | ⟨keep, entry, crosses, edge, onward⟩
    · exact ReachWithin.refl unequal
    · exact reaches_after_immediate_exit orientation keep edge crosses onward
  exact ⟨z, initial.2.2, initial.1, toExit.trans beyond⟩

def InvisibleEdgeAugmentation (bucket : V → Bucket) (possible invisible : V → V → Prop)
    (compatible : WorldTerms.Graph V → Prop)
    (augmented : WorldTerms.Graph V → (V → V → Prop) → Prop) : Prop :=
  ∀ graph selected, compatible graph → BucketOrientation bucket possible graph.parent selected →
    ∀ source child, selected source → invisible source child → graph.parent source child →
      ∃ bidirected, augmented graph bidirected ∧ bidirected source child

/-- The two possible placements of the first invisible edge in Appendix
G, followed by one compatible augmentation of a selected-source arrow. -/
theorem invisible_parent_realizes_treatment_bow
    {compatible : WorldTerms.Graph V → Prop} {invisible : V → V → Prop}
    {augmented : WorldTerms.Graph V → (V → V → Prop) → Prop}
    (choose : SelectedOrientations bucket possible compatible)
    (respects : ∀ graph, compatible graph → ∀ a b, graph.parent a b → possible a b)
    (internalInvisible : ∀ a b, bucket a = bucket b → possible a b → invisible a b)
    (augment : InvisibleEdgeAugmentation bucket possible invisible compatible augmented)
    {treatment child outcome : V} (input : possible treatment child)
    (firstInvisible : invisible treatment child)
    (retained : ReachWithin possible (· ≠ treatment) child outcome) :
    ∃ graph bidirected z, augmented graph bidirected ∧
      graph.parent treatment z ∧ bidirected treatment z ∧
      ReachWithin graph.parent (· ≠ treatment) z outcome := by
  classical
  by_cases same : bucket treatment = bucket child
  · obtain ⟨graph, admissible, orientation⟩ :=
      choose (· = treatment) (singleton_one_per_bucket bucket treatment)
    obtain ⟨z, inSame, first, route⟩ :=
      selected_first_edge_from_circle orientation rfl same.symm input retained
    have invisibleFirst := internalInvisible treatment z inSame.symm (respects graph admissible _ _ first)
    obtain ⟨bidirected, allowed, bow⟩ := augment graph _ admissible orientation treatment z rfl
      invisibleFirst first
    exact ⟨graph, bidirected, z, allowed, first, bow, route⟩
  · obtain ⟨graph, admissible, orientation⟩ :=
      choose (fun x => x = treatment ∨ x = child) (pair_one_per_bucket same)
    have first := orientation.outside treatment child child same rfl input
    obtain ⟨bidirected, allowed, bow⟩ := augment graph _ admissible orientation treatment child
      (.inl rfl) firstInvisible first
    exact ⟨graph, bidirected, child, allowed, first, bow, selected_reachability orientation (.inr rfl) retained⟩

#print axioms invisible_parent_realizes_treatment_bow

end CtfLean.PAGParallelInvisibleOrientation
