import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedVisibleContextFailure

/-! A disagreement at two responses in one bucket occurs already at an
adjacent circle pair. If either output of such a pair were free, the
coherent circle input would force a natural copy in the other response's
world, and both outside arguments would agree by stable signatures. -/
namespace CtfLean.PAGUnnestedSameBucketConflict

open WorldTerms BowDownward IntrinsicSinks LatentProjection
open PAGUnnestedNamedRefinement PAGUnnestedBlockRetention PAGUnnestedRetainedDiagram
open PAGUnnestedPrefixContexts PAGUnnestedContextConflict
open PAGRootedCompletion PAGSemanticCircleBuckets
open PAGParallelSharedBlocks (Blocks)
open private CircleAdj circle_edge_reverse from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGSemanticCircleBuckets

variable {V : Type} [Fintype V] {Value : V → Type} {n : Nat} {B : V → Type}
variable {worlds : Fin n → HardIntervention Value} {atoms : List (WorldAtom Value n)}
variable {blocks : Blocks (hardPlan worlds) B} {reference : Diagram V}

private theorem free_circle_neighbor_forces_same_input
    (stable : StableSignatures atoms blocks (possibleParent reference))
    (boundary : BoundaryPass reference atoms blocks)
    {p x y : V} (insideX : x ∈ Scope reference atoms blocks) (insideY : y ∈ Scope reference atoms blocks)
    (circle : CircleEdge reference y x) (intoY : possibleParent reference p y)
    {b : B y} (free : outputTerm y insideY = .inr b) :
    inputTerm p x insideX = inputTerm p y insideY := by
  obtain ⟨hy,equal⟩ := boundary.circle y x insideX circle
  have occurrence : inputSignature atoms blocks (selectedCopy x insideX).val y = .inr b := equal.trans free
  obtain ⟨source,origin,below⟩ := free_input_provenance occurrence
  have sameBlock := below.trans ((free_output_identity free).1.symm.trans (selected_copy_block y hy).symm)
  have sameWorld := hard_plan_resolved_copy_same_world origin
  have chosen := stable y source (selectedCopy y insideY) sameBlock p intoY
  change inputSignature atoms blocks (selectedCopy x insideX).val p =
    inputSignature atoms blocks (selectedCopy y insideY).val p
  rwa [sameWorld] at chosen

theorem conflicting_circle_neighbors_are_original_outputs
    (stable : StableSignatures atoms blocks (possibleParent reference))
    (boundary : BoundaryPass reference atoms blocks)
    {p x y : V} (insideX : x ∈ Scope reference atoms blocks) (insideY : y ∈ Scope reference atoms blocks)
    (circle : CircleEdge reference x y)
    (intoX : possibleParent reference p x) (intoY : possibleParent reference p y)
    (different : inputTerm p x insideX ≠ inputTerm p y insideY) :
    (∃ a, outputTerm x insideX = .inl a) ∧ (∃ b, outputTerm y insideY = .inl b) := by
  constructor
  · cases kind : outputTerm x insideX with
    | inl a => exact ⟨a,rfl⟩
    | inr b =>
      exact (different (free_circle_neighbor_forces_same_input stable boundary insideY insideX
        circle intoX kind).symm).elim
  · cases kind : outputTerm y insideY with
    | inl b => exact ⟨b,rfl⟩
    | inr a =>
      exact (different (free_circle_neighbor_forces_same_input stable boundary insideX insideY
        (circle_edge_reverse circle) intoY kind)).elim

theorem conflicting_inputs_in_bucket_find_queried_circle_neighbors
    (stable : StableSignatures atoms blocks (possibleParent reference))
    (boundary : BoundaryPass reference atoms blocks)
    (uniformIncoming : PAGParallelActiveRoutes.UniformIncoming (bucketOf reference) (possibleParent reference))
    {p x y : V} (insideX : x ∈ Scope reference atoms blocks) (insideY : y ∈ Scope reference atoms blocks)
    (same : bucketOf reference x = bucketOf reference y)
    (external : bucketOf reference p ≠ bucketOf reference x) (intoX : possibleParent reference p x)
    (difference : inputTerm p x insideX ≠ inputTerm p y insideY) :
    ∃ (s t : V) (isS : s ∈ Scope reference atoms blocks) (isT : t ∈ Scope reference atoms blocks),
      bucketOf reference x = bucketOf reference s ∧ CircleEdge reference s t ∧
      possibleParent reference p s ∧ possibleParent reference p t ∧
      inputTerm p s isS ≠ inputTerm p t isT ∧
      (∃ a, outputTerm s isS = .inl a) ∧ (∃ b, outputTerm t isT = .inl b) := by
  classical
  let scope := Scope reference atoms blocks
  let value (s : V) : Value p ⊕ B p :=
    if hs : s ∈ scope then inputTerm p s hs else inputTerm p x insideX
  have included (s : V) (linked : bucketOf reference x = bucketOf reference s) : s ∈ scope :=
    boundary.whole x s insideX linked
  have incoming (s : V) (linked : bucketOf reference x = bucketOf reference s) :
      possibleParent reference p s := uniformIncoming p x s external linked intoX
  have path : Walk (CircleAdj reference) x y := Quotient.exact same
  have someDifference : value x ≠ value y := by
    simpa only [value,scope,dite_eq_left insideX,dite_eq_left insideY] using difference
  have adjacent : ∃ s t, bucketOf reference x = bucketOf reference s ∧ CircleEdge reference s t ∧
      value s ≠ value t := by
    clear difference insideY
    revert same someDifference
    induction path with
    | refl => intro _ different; exact (different rfl).elim
    | @tail v w head arc ih =>
      intro _ diff
      have sameV : bucketOf reference x = bucketOf reference v := Quotient.sound head
      by_cases equal : value x = value v
      · exact ⟨v,w,sameV,arc,fun agree => diff (equal.trans agree)⟩
      · exact ih sameV equal
  obtain ⟨s,t,joined,circle,unequal⟩ := adjacent
  have joinedT := joined.trans (circle_same_bucket circle)
  have hs := included s joined
  have ht := included t joinedT
  have differ : inputTerm p s hs ≠ inputTerm p t ht := by
    simpa only [value,scope,dite_eq_left hs,dite_eq_left ht] using unequal
  have exactNames := conflicting_circle_neighbors_are_original_outputs stable boundary hs ht circle
    (incoming s joined) (incoming t joinedT) differ
  exact ⟨s,t,hs,ht,joined,circle,incoming s joined,incoming t joinedT,differ,exactNames⟩

#print axioms conflicting_circle_neighbors_are_original_outputs
#print axioms conflicting_inputs_in_bucket_find_queried_circle_neighbors

end CtfLean.PAGUnnestedSameBucketConflict
