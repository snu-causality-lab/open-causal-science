import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelContextEvent
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelContextCounterpair

/-! Each actual retained mechanism uses the original treatment label
of the unique retained possible-parent quotient representative. -/

namespace CtfLean.PAGParallelRetainedContextRows

open WorldTerms IntrinsicSinks Congruence
open PAGParallelAncestry PAGParallelOccurrences PAGParallelRefinement PAGParallelRefinementProvenance
open PAGParallelSharedBlocks PAGParallelQuotientSupport PAGParallelContextEvent
open PAGParallelActiveRoutes PAGParallelRepeatedRows NormalizedComponentAtoms CanonicalTermDAG

variable {V : Type} {Value : V → Type} {graph : WorldTerms.Graph V}
variable [DecidableEq V] {k : Nat} {B : V → Type}
variable (query : ParallelQuery Value k)

private theorem free_world_raw_walk {possible : V → V → Prop} {world : Fin (k + 1)}
    {allowed : V → Prop} {x y : V} (path : ReachWithin possible allowed x y)
    (free : ∀ p, allowed p → query.plan world p = .unassigned) :
    Walk (rawEdge possible) ⟨x, world, free x path.1⟩ ⟨y, world, free y path.target⟩ := by
  obtain ⟨start, route⟩ := path
  induction route with
  | refl => exact .refl _
  | @tail p q earlier edge ih =>
    exact .tail ih ⟨edge.1, resolved_when_unassigned
      (free p ((show ReachWithin possible allowed x p from ⟨start, earlier⟩).target))⟩

private theorem receiving_input_is_source {x : V} {source : Fin k} (other : x ≠ query.treatment)
    (assigned : query.sourceAt x = some source) :
    resolveInput query.plan (Fin.last k) x = .inr ⟨source.castSucc, source_unassigned query source other⟩ := by
  have natural : query.plan (Fin.last k) x = .natural source.castSucc (by exact source.isLt) := by
    unfold ParallelQuery.plan
    rw [dite_eq_right other, dite_eq_left (show (Fin.last k).val = k from rfl), assigned]
  rw [resolveInput.eq_def query.plan (Fin.last k) x]
  split <;> simp_all [resolved_when_unassigned (source_unassigned query source other)]

private theorem actual_ancestral_copy_is_raw_predecessor {copy : Copy query.plan}
    (actual : RawAncestorCopy query graph.parent copy.2.val copy.1) :
    Walk (rawEdge graph.parent) copy (queriedCopy query) := by
  obtain ⟨x, available⟩ := copy
  rcases actual with ⟨receiver, path⟩ | ⟨j, source, src, assigned, before, after⟩
  · have raw :=
      free_world_raw_walk query path (fun p h => receiver_unassigned query h.1 h.2)
    have sameCopy : available = ⟨Fin.last k, receiver_unassigned query path.1.1 path.1.2⟩ :=
      Subtype.ext receiver
    rw [sameCopy]
    exact raw
  · have initial := free_world_raw_walk query before (fun p h => source_unassigned query source h)
    have different : j ≠ query.outcome := by
      intro equal
      subst j
      rw [query.outcomeUnassigned] at assigned
      cases assigned
    obtain ⟨p, crossing, rest⟩ := (first_edge after.2).resolve_left different
    have remaining : ReachWithin graph.parent (ReceivingVertices query) p query.outcome :=
      (reach_after_rank (graph.parentBefore crossing.1)
        (show ReachWithin graph.parent _ p query.outcome from ⟨crossing.2, rest⟩)).weaken
        (fun _ h => ⟨h.1.1, h.1.2.resolve_right h.2⟩)
    have suffix := free_world_raw_walk query remaining (fun p h => receiver_unassigned query h.1 h.2)
    have sameCopy : available = ⟨source.castSucc, source_unassigned query source before.1⟩ :=
      Subtype.ext src
    rw [sameCopy]
    have rawEdgeIntoReceiving : rawEdge graph.parent
        ⟨j, source.castSucc, source_unassigned query source before.target⟩
        ⟨p, Fin.last k, receiver_unassigned query remaining.1.1 remaining.1.2⟩ :=
      ⟨crossing.1, receiving_input_is_source query before.target assigned⟩
    exact (Walk.tail initial rawEdgeIntoReceiving).trans suffix

private theorem raw_predecessor_is_quotient_retained {possible : V → V → Prop}
    (blocks : Blocks query.plan B) (restricts : ∀ p x, graph.parent p x → possible p x)
    {copy : Copy query.plan} (raw : Walk (rawEdge graph.parent) copy (queriedCopy query)) :
    RetainedCopy query blocks possible copy := by
  have transfer {first last : Copy query.plan} (route : Walk (rawEdge graph.parent) first last) :
      Walk (quotientEdge blocks possible) (commonBlock blocks first) (commonBlock blocks last) := by
    induction route with
    | refl => exact .refl _
    | tail _ edge ih =>
      exact .tail ih ⟨_, _, ⟨restricts _ _ edge.1, edge.2⟩, rfl, rfl⟩
  exact transfer raw

set_option maxHeartbeats 1000000 in
theorem actual_retained_mechanism_has_prescribed_label {possible : V → V → Prop}
    (blocks : Blocks query.plan B) (stable : StableSignatures blocks possible)
    (restricts : ∀ p x, graph.parent p x → possible p x)
    (retained : Finset V) (representatives : RetainedRepresentatives query blocks possible retained)
    (level : V → Value query.treatment)
    (labelMatches : ∀ x hx, graph.parent query.treatment x →
      level x = hardLabel query (representatives.representative x hx).val)
    {x : V} (reach : ReachWithin graph.parent (· ≠ query.treatment) x query.outcome)
    (treats : graph.parent query.treatment x) :
    HasTreatmentRow query treats (level x) := by
  obtain ⟨copy, provenance⟩ := directed_ancestor_has_copy query reach
  have raw := actual_ancestral_copy_is_raw_predecessor query (copy := ⟨x, copy⟩) provenance
  have inQuotient := raw_predecessor_is_quotient_retained query blocks restricts raw
  have included := (representatives.retained_iff x).mpr ⟨copy, inQuotient⟩
  let repr := representatives.representative x included
  have same := representatives.unique x copy repr inQuotient
    (representatives.representative_retained x included)
  have original := raw_ancestor_actual_term query provenance
  rw [same_block_same_compiled_term stable restricts copy repr same,
    compile.eq_def graph query.plan repr.val x, repr.property] at original
  refine ⟨_, original, ?_⟩
  rw [compile_eq_resolved query.plan,
    treatment_resolves_to_label query, resolvedTerm, labelMatches x included treats]

#print axioms actual_retained_mechanism_has_prescribed_label

end CtfLean.PAGParallelRetainedContextRows
