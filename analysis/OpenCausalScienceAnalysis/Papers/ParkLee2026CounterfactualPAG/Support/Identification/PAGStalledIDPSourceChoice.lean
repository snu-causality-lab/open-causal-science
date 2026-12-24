import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGOrdinaryBoundaryRemoval
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelPcBucketTransfer
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.LEGSeedFromPAG

/-! Algorithm 1's stalled recursive Identify frame supplies the source
choices used by Jaber et al. (2019), Lemma 2. The marks and the bucket
partition are those of the original PAG. -/

namespace CtfLean.PAGStalledIDPSourceChoice

open BowDownward LatentProjection LoyalMAGCompletion MSeparation
open PAGRootedCompletion PAGStandardAugmentation PAGParallelPrefixPc
open PAGParallelBucketPcPaths PAGParallelPcBucketTransfer PAGBucketReachability
open PAGParallelOrientedRows PAGParallelActiveRoutes PAGBucketElimination
open PAGOrdinaryActualBucketRemoval PAGOrdinaryBoundaryRemoval FiniteExogenous

open private replace_bucket_path_start from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelBucketPcPaths

variable {V Bucket : Type} {reference : Diagram V} {bucket : V → Bucket}

/-- Region of one target bucket in the target-induced subgraph,
using pairwise pc followed by whole-bucket closure. -/
def InRegionOfBucket (reference : Diagram V) (bucket : V → Bucket)
    (target : Finset V) (anchor : Bucket) (x : V) : Prop :=
  ∃ s ∈ target, bucket s = anchor ∧
    ∃ t ∈ target, bucket t = bucket x ∧ PcRelated reference (· ∈ target) s t

/-- The two failed branch tests at lines 6 and 9 of Identify,
together with the checks that precede both. -/
structure StalledFrame (reference : Diagram V) (bucket : V → Bucket) (current target : Finset V) : Prop where
  nonempty : target.Nonempty
  strict : target ⊂ current
  wholeCurrent : IsWhole bucket current
  wholeTarget : IsWhole bucket target
  noRemoval : ∀ v ∈ current, v ∉ target →
    ¬ Eligible reference current (open Classical in current.filter (fun x => bucket x = bucket v))
  noDecomposition : ∀ v ∈ target, ∀ x ∈ target,
    InRegionOfBucket reference bucket target (bucket v) x

/-- The selected source in an outside bucket must itself be
blocked by a child in a different bucket and in its own pc cover. -/
def BlockedSource (reference : Diagram V) (bucket : V → Bucket)
    (current : Finset V) (x : V) : Prop :=
  ∃ child ∈ current, bucket child ≠ bucket x ∧
    possibleParent reference x child ∧ PcRelated reference (· ∈ current) x child

private theorem choose_blocked_source {current target : Finset V}
    (frame : StalledFrame reference bucket current target)
    {v : V} (present : v ∈ current) (outside : v ∉ target) :
    ∃ x ∈ current, bucket x = bucket v ∧ BlockedSource reference bucket current x := by
  classical
  apply Classical.byContradiction
  intro absent
  apply frame.noRemoval v present outside
  intro source included child admissible other possible related
  obtain ⟨sourceCurrent, same⟩ := Finset.mem_filter.mp included
  have distinct : bucket child ≠ bucket source := fun equal =>
    other (Finset.mem_filter.mpr ⟨admissible, equal.trans same⟩)
  exact absent ⟨source, sourceCurrent, same, child, admissible, distinct, possible, related⟩

private theorem first_edge_into_latest_bucket
    {target : Finset V} {s t : V} {a : Bool} {middle : List V}
    (rank : Bucket → Nat)
    (ptOrder : ∀ p x, possibleParent reference p x →
      bucket p ≠ bucket x → rank (bucket p) < rank (bucket x))
    (latest : ∀ x ∈ target, rank (bucket x) ≤ rank (bucket s))
    (ends : t ∈ target) (path : BucketPcPath reference bucket (· ∈ target) s false t a middle) :
    BucketPcPath reference bucket (· ∈ target) s true t a middle := by
  classical
  have firstHead {x : V} {b : Bool} (inside : x ∈ target) (different : bucket s ≠ bucket x)
      (edge : PcIncidence reference s false x b) : PcIncidence reference s true x b := by
    refine ⟨edge.1, edge.2.1, edge.2.2.1, ?_, edge.2.2.2.2⟩
    intro _
    apply Classical.byContradiction
    intro absent
    exact Nat.not_lt_of_ge (latest x inside) (ptOrder s x ⟨edge.1, absent⟩ different)
  cases path with
  | single different edge => exact .single different (firstHead ends different edge)
  | prepend different separated distinct edge inside tail =>
    exact .prepend different separated distinct (firstHead inside different edge) inside tail

private theorem choose_inner_source {current target : Finset V}
    (frame : StalledFrame reference bucket current target)
    (membership : BucketMarks reference bucket) (uniform : UniformPcHead reference bucket)
    (rank : Bucket → Nat)
    (ptOrder : ∀ p x, possibleParent reference p x →
      bucket p ≠ bucket x → rank (bucket p) < rank (bucket x))
    {root v : V} (rootIn : root ∈ target)
    (latest : ∀ x ∈ target, rank (bucket x) ≤ rank (bucket root)) (inTarget : v ∈ target) :
    ∃ x ∈ target, bucket x = bucket v ∧ PcRelated reference (· ∈ target) root x := by
  classical
  by_cases same : bucket root = bucket v
  · exact ⟨root, rootIn, same, rootIn, rootIn, .inl rfl⟩
  obtain ⟨s, inS, sBucket, t, inT, tBucket, _, _, equal | ⟨_, route⟩⟩ :=
    frame.noDecomposition root rootIn v inTarget
  · exact (same (sBucket.symm.trans ((congrArg bucket equal).trans tBucket))).elim
  have different : bucket s ≠ bucket t := fun joined => same (sBucket.symm.trans (joined.trans tBucket))
  obtain ⟨middle, shortened⟩ := pc_path_has_distinct_bucket_representatives membership uniform route different
  have intoS := first_edge_into_latest_bucket rank ptOrder
    (fun x inX => sBucket ▸ latest x inX) inT shortened
  have atRoot : BucketPcPath reference bucket (· ∈ target) root false t false middle :=
    replace_bucket_path_start uniform intoS sBucket
  exact ⟨t, inT, tBucket, rootIn, inT, .inr ⟨middle, atRoot.is_pc_path⟩⟩

/-- Data carried by the source choices in the actually stalled frame. -/
structure SourceChoices (reference : Diagram V) (bucket : V → Bucket)
    (current target : Finset V) (root : V) (selected : V → Prop) : Prop where
  rootIsLatestSource : selected root
  onePerBucket : OneSourcePerBucket bucket selected
  active : ∀ x, selected x → x ∈ current
  represented : ∀ v ∈ current, ∃ x, selected x ∧ bucket x = bucket v
  outerBlocked : ∀ x, selected x → x ∉ target → BlockedSource reference bucket current x
  innerPc : ∀ x, selected x → x ∈ target → PcRelated reference (· ∈ target) root x

set_option maxHeartbeats 1000000 in
/-- Lemma 2's source choices follow from the exact branch tests.
Every selected inner source is related to the same fixed vertex of
the latest target bucket. -/
theorem stalled_frame_has_Lemma2_source_choices
    {current target : Finset V} (frame : StalledFrame reference bucket current target)
    (membership : BucketMarks reference bucket) (uniform : UniformPcHead reference bucket)
    (rank : Bucket → Nat)
    (ptOrder : ∀ p x, possibleParent reference p x →
      bucket p ≠ bucket x → rank (bucket p) < rank (bucket x)) :
    ∃ root ∈ target, (∀ x ∈ target, rank (bucket x) ≤ rank (bucket root)) ∧
      ∃ selected, SourceChoices reference bucket current target root selected := by
  classical
  obtain ⟨root, inTarget, latest⟩ := Finset.exists_max_image target (fun x => rank (bucket x)) frame.nonempty
  let Active := {b : Bucket // ∃ x ∈ current, bucket x = b}
  have candidates (b : Active) : ∃ x ∈ current, bucket x = b.val ∧
      (bucket x = bucket root → x = root) ∧
      (x ∈ target → PcRelated reference (· ∈ target) root x) ∧
      (x ∉ target → BlockedSource reference bucket current x) := by
    by_cases rootBucket : b.val = bucket root
    · exact ⟨root, frame.strict.subset inTarget, rootBucket.symm, fun _ => rfl,
        fun h => ⟨h,h,.inl rfl⟩, fun excluded => (excluded inTarget).elim⟩
    obtain ⟨v, there, ofBucket⟩ := b.property
    by_cases inner : v ∈ target
    · obtain ⟨x, hx, same, related⟩ :=
        choose_inner_source frame membership uniform rank ptOrder inTarget latest inner
      have chosen := same.trans ofBucket
      exact ⟨x, frame.strict.subset hx, chosen, fun notThere => (rootBucket (chosen.symm.trans notThere)).elim,
        fun _ => related, fun notTarget => (notTarget hx).elim⟩
    · obtain ⟨x, hx, same, blocked⟩ := choose_blocked_source frame there inner
      have chosen := same.trans ofBucket
      exact ⟨x, hx, chosen, fun notThere => (rootBucket (chosen.symm.trans notThere)).elim,
        fun present => (inner (frame.wholeTarget x v present same)).elim, fun _ => blocked⟩
  let choose (b : Active) := (candidates b).choose
  let selects (x : V) := ∃ b, choose b = x
  have fits (b : Active) := (candidates b).choose_spec
  let rootBucket : Active := ⟨bucket root, root, frame.strict.subset inTarget, rfl⟩
  refine ⟨root, inTarget, latest, selects, ⟨rootBucket, (fits rootBucket).2.2.1 (fits rootBucket).2.1⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · rintro x y ⟨bx, rfl⟩ ⟨byy, rfl⟩ same
    have sameBucket : bx = byy := Subtype.ext ((fits bx).2.1.symm.trans (same.trans (fits byy).2.1))
    rw [sameBucket]
  · rintro _ ⟨bx, rfl⟩
    exact (fits bx).1
  · intro v active
    let bx : Active := ⟨bucket v, v, active, rfl⟩
    exact ⟨choose bx, ⟨bx, rfl⟩, (fits bx).2.1⟩
  · rintro _ ⟨bx, rfl⟩ outside
    exact (fits bx).2.2.2.2 outside
  · rintro _ ⟨bx, rfl⟩ inside
    exact (fits bx).2.2.2.1 inside

set_option maxHeartbeats 1000000 in
theorem stalled_frame_has_Lemma2_standard_orientation [DecidableEq V] [Fintype V]
    {current target : Finset V} (frame : StalledFrame reference bucket current target)
    (referenceMAG : BaseMAG reference) (finite : Enumerated V)
    (membership : BucketMarks reference bucket) (uniform : UniformPcHead reference bucket)
    (simplicial : TwoSimplicialVertices bucket (possibleParent reference))
    (incoming : UniformIncoming bucket (possibleParent reference)) (rank : Bucket → Nat)
    (ptOrder : ∀ p x, possibleParent reference p x →
      bucket p ≠ bucket x → rank (bucket p) < rank (bucket x)) :
    ∃ root ∈ target, (∀ x ∈ target, rank (bucket x) ≤ rank (bucket root)) ∧
      ∃ selected, SourceChoices reference bucket current target root selected ∧
        ∃ graph : WorldTerms.Graph V, StandardDirectedPart reference graph ∧
          BucketOrientation bucket (possibleParent reference) graph.parent selected := by
  obtain ⟨root, inTarget, latest, selected, choices⟩ :=
    stalled_frame_has_Lemma2_source_choices frame membership uniform rank ptOrder
  exact ⟨root, inTarget, latest, selected, choices,
    standard_orientations_of_bucket_marks referenceMAG
      (LEGSeedFromPAG.valid_circle_completion referenceMAG finite) membership simplicial rank ptOrder incoming
      selected choices.onePerBucket⟩

/-- Under the invisible-incoming condition on the subtarget in the
initial outcome, a stalled frame still contains an intervention vertex.
Choosing one source from its original bucket retains an intervention. -/
theorem stalled_frame_sources_include_original_intervention
    {current target outcome : Finset V} {root : V} {selected : V → Prop}
    (frame : StalledFrame reference bucket current target)
    (choices : SourceChoices reference bucket current target root selected)
    (outcomeWhole : IsWhole bucket outcome)
    (boundary : NoInvisibleIncoming reference outcome target)
    (rank : Bucket → Nat)
    (ptOrder : ∀ p x, possibleParent reference p x →
      bucket p ≠ bucket x → rank (bucket p) < rank (bucket x)) :
    ∃ x, selected x ∧ x ∉ outcome := by
  classical
  apply Classical.byContradiction
  intro noSelected
  have allInside : current ⊆ outcome := by
    intro x present
    obtain ⟨chosen, wasChosen, same⟩ := choices.represented x present
    exact outcomeWhole chosen x
      (Classical.byContradiction (fun gone => noSelected ⟨chosen, wasChosen, gone⟩)) same
  let outside := current \ target
  have existsOutside : outside.Nonempty :=
    Finset.sdiff_nonempty.mpr (fun included => (Finset.ssubset_iff_subset_ne.mp frame.strict).2
      (Finset.Subset.antisymm frame.strict.subset included))
  obtain ⟨v, ranked, latest⟩ := Finset.exists_max_image
    outside (fun x => rank (bucket x)) existsOutside
  obtain ⟨active, gone⟩ := Finset.mem_sdiff.mp ranked
  apply frame.noRemoval v active gone
  exact latest_outside_bucket_is_eligible rank ptOrder frame.wholeTarget
    (fun p present cross x inside => boundary p (allInside present) cross x inside) gone
    (fun p present cross => latest p (Finset.mem_sdiff.mpr ⟨present, cross⟩))

#print axioms stalled_frame_has_Lemma2_source_choices
#print axioms stalled_frame_has_Lemma2_standard_orientation
#print axioms stalled_frame_sources_include_original_intervention

end CtfLean.PAGStalledIDPSourceChoice
