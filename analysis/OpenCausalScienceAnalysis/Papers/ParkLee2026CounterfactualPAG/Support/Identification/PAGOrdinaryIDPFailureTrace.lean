import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGStalledIDPSourceChoice

/-! Algorithm 1's structural failure trace for the ordinary whole
target call. At a failing terminal frame we retain the two tests
at lines 6 and 9 and the original-outcome boundary. -/

namespace CtfLean.PAGOrdinaryIDPFailureTrace

open BowDownward PAGRootedCompletion PAGParallelAncestry PAGParallelPrefixPc
open PAGOrdinaryActualBucketRemoval PAGOrdinaryBoundaryRemoval PAGStalledIDPSourceChoice

variable {V Bucket : Type} {reference : Diagram V} {bucket : V → Bucket}

def regionPredicate (reference : Diagram V) (bucket : V → Bucket)
    (scope seed : Finset V) (x : V) : Prop :=
  ∃ s ∈ seed, ∃ t ∈ scope, bucket t = bucket x ∧ PcRelated reference (· ∈ scope) s t

noncomputable def region (reference : Diagram V) (bucket : V → Bucket)
    (scope seed : Finset V) : Finset V :=
  @Finset.filter V (regionPredicate reference bucket scope seed) (fun _ => Classical.propDecidable _) scope

theorem mem_region {scope seed : Finset V} {x : V} :
    x ∈ region reference bucket scope seed ↔ x ∈ scope ∧ regionPredicate reference bucket scope seed x :=
  @Finset.mem_filter V (regionPredicate reference bucket scope seed) (fun _ => Classical.propDecidable _) scope x

theorem region_is_subset (scope seed : Finset V) : region reference bucket scope seed ⊆ scope :=
  fun _ inside => (mem_region.mp inside).1

theorem region_keeps_whole_buckets {scope seed : Finset V} (whole : IsWhole bucket scope) :
    IsWhole bucket (region reference bucket scope seed) := by
  rintro x y present same
  have ⟨active, s, hs, t, ht, bucketOfT, related⟩ := mem_region.mp present
  exact mem_region.mpr ⟨whole x y active same,s,hs,t,ht,bucketOfT.trans same,related⟩

theorem intersection_keeps_whole_buckets [DecidableEq V] {A B : Finset V}
    (left : IsWhole bucket A) (right : IsWhole bucket B) : IsWhole bucket (A ∩ B) := by
  intro x y here equal
  obtain ⟨inA,inB⟩ := Finset.mem_inter.mp here
  exact Finset.mem_inter.mpr ⟨left x y inA equal,right x y inB equal⟩

/-- Supplementary Lemma 4, with visibility inherited from the
original PAG and an induced region evaluated inside its scope. -/
def RegionHasNoInvisibleIncoming (reference : Diagram V) (bucket : V → Bucket) : Prop :=
  ∀ scope seed : Finset V, IsWhole bucket scope → seed ⊆ scope →
    NoInvisibleIncoming reference scope (region reference bucket scope seed)

private theorem boundary_descends {initial scope target : Finset V}
    (subset : target ⊆ scope) (first : NoInvisibleIncoming reference initial scope)
    (second : NoInvisibleIncoming reference scope target) :
    NoInvisibleIncoming reference initial target := by
  classical
  intro p here outside x inTarget
  by_cases inScope : p ∈ scope
  · exact second p inScope outside x inTarget
  · exact first p here inScope x (subset inTarget)

private theorem intersection_boundary [DecidableEq V] {scope A B : Finset V}
    (first : NoInvisibleIncoming reference scope A) (second : NoInvisibleIncoming reference scope B) :
    NoInvisibleIncoming reference scope (A ∩ B) := by
  classical
  intro p present excluded x both
  by_cases inA : p ∈ A
  · exact second p present (fun inB => excluded (Finset.mem_inter.mpr ⟨inA,inB⟩))
      x (Finset.mem_inter.mp both).2
  · exact first p present inA x (Finset.mem_inter.mp both).1

variable [DecidableEq V] [DecidableEq Bucket]

def bucketIn (current : Finset V) (bucket : V → Bucket) (v : V) : Finset V :=
  current.filter (fun x => bucket x = bucket v)

def noAvailableRemoval (reference : Diagram V) (bucket : V → Bucket) (current target : Finset V) : Prop :=
  ∀ v ∈ current, v ∉ target → ¬ Eligible reference current (bucketIn current bucket v)

noncomputable def subtargets (reference : Diagram V) (bucket : V → Bucket)
    (target : Finset V) (v : V) : List (Finset V) :=
  let left := region reference bucket target (bucketIn target bucket v)
  let right := region reference bucket target (target \ left)
  [left, right, left ∩ right]

/-- The only ways a recursive Identify call propagates failure.
A removal keeps the target. A decomposition recurses on the two
regions and their intersection. The terminal frame is line 12. -/
inductive IdentifyFailureTrace (reference : Diagram V) (bucket : V → Bucket) :
    Finset V → Finset V → Prop where
  | stalled {current target : Finset V} :
      StalledFrame reference bucket current target → IdentifyFailureTrace reference bucket current target
  | removed {current target : Finset V} {v : V} :
      target.Nonempty → target ⊂ current → v ∈ current → v ∉ target → IsWhole bucket target →
      Eligible reference current (bucketIn current bucket v) →
      IdentifyFailureTrace reference bucket (current \ bucketIn current bucket v) target →
      IdentifyFailureTrace reference bucket current target
  | decomposed {current target child : Finset V} {v : V} :
      target.Nonempty → target ⊂ current → v ∈ target →
      noAvailableRemoval reference bucket current target →
      region reference bucket target (bucketIn target bucket v) ⊂ target →
      child ∈ subtargets reference bucket target v →
      IdentifyFailureTrace reference bucket current child →
      IdentifyFailureTrace reference bucket current target

private theorem subtarget_has_boundary (regions : RegionHasNoInvisibleIncoming reference bucket)
    {target child : Finset V} {v : V} (whole : IsWhole bucket target)
    (isChild : child ∈ subtargets reference bucket target v) :
    child ⊆ target ∧ IsWhole bucket child ∧ NoInvisibleIncoming reference target child := by
  let left := region reference bucket target (bucketIn target bucket v)
  let right := region reference bucket target (target \ left)
  change child ∈ [left,right,left ∩ right] at isChild
  have leftSubset : left ⊆ target := region_is_subset _ _
  have rightSubset : right ⊆ target := region_is_subset _ _
  have leftWhole : IsWhole bucket left := region_keeps_whole_buckets whole
  have rightWhole : IsWhole bucket right := region_keeps_whole_buckets whole
  have leftBoundary : NoInvisibleIncoming reference target left :=
    regions _ _ whole (Finset.filter_subset _ _)
  have rightBoundary : NoInvisibleIncoming reference target right :=
    regions _ _ whole Finset.sdiff_subset
  simp only [List.mem_cons, List.not_mem_nil, or_false] at isChild
  rcases isChild with rfl | rfl | rfl
  · exact ⟨leftSubset,leftWhole,leftBoundary⟩
  · exact ⟨rightSubset,rightWhole,rightBoundary⟩
  · exact ⟨fun _ held => leftSubset (Finset.mem_inter.mp held).1,
      intersection_keeps_whole_buckets leftWhole rightWhole,intersection_boundary leftBoundary rightBoundary⟩

theorem failed_IDP_trace_yields_stalled_subtarget
    (regions : RegionHasNoInvisibleIncoming reference bucket)
    {initial current target : Finset V}
    (execution : IdentifyFailureTrace reference bucket current target)
    (subset : target ⊆ initial) (whole : IsWhole bucket target)
    (boundary : NoInvisibleIncoming reference initial target) :
    ∃ remaining final, StalledFrame reference bucket remaining final ∧
      final ⊆ initial ∧ NoInvisibleIncoming reference initial final := by
  induction execution with
  | stalled frame => exact ⟨_,_,frame,subset,boundary⟩
  | removed _ _ _ _ _ _ _ ih => exact ih subset whole boundary
  | decomposed _ _ _ _ _ chosen _ ih =>
    obtain ⟨sub,wholeSub,childBoundary⟩ := subtarget_has_boundary regions whole chosen
    exact ih (sub.trans subset) wholeSub (boundary_descends sub boundary childBoundary)

omit [DecidableEq V] in
/-- For intervention on the entire complement, the possible-ancestor
preprocessing in Algorithm 1 returns the original target exactly. -/
theorem whole_target_is_its_possible_ancestral_reduction (target : Finset V) (x : V) :
    (∃ y ∈ target, ReachWithin (possibleParent reference) (· ∈ target) x y) ↔ x ∈ target :=
  ⟨fun ⟨_,_,route⟩ => route.1, fun inside => ⟨x,inside,.refl inside⟩⟩

#print axioms failed_IDP_trace_yields_stalled_subtarget
#print axioms whole_target_is_its_possible_ancestral_reduction

end CtfLean.PAGOrdinaryIDPFailureTrace
