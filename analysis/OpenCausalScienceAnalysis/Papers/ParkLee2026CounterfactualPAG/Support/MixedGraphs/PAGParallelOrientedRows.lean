import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGBucketReachability
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelRefinementProvenance

/-! The visible-treatment cases in Appendix G that retain two distinct
hard rows. Every cited route is realized in one selected orientation of
the original possible-parent graph. -/

namespace CtfLean.PAGParallelOrientedRows

open PAGParallelAncestry PAGParallelRefinementProvenance PAGParallelOccurrences
open PAGBucketReachability

variable {V Bucket : Type} {Value : V → Type} {k : Nat}

def SelectedOrientations (bucket : V → Bucket) (possible : V → V → Prop)
    (compatible : WorldTerms.Graph V → Prop) : Prop :=
  ∀ selected, OneSourcePerBucket bucket selected →
    ∃ graph, compatible graph ∧ BucketOrientation bucket possible graph.parent selected

def BucketConnected (bucket : V → Bucket) (possible : V → V → Prop) : Prop :=
  ∀ a b, bucket a = bucket b →
    ReachWithin possible (fun x => bucket x = bucket a) a b

def ImmediateExit (bucket : V → Bucket) (possible : V → V → Prop)
    (allowed : V → Prop) (start finish : V) : Prop :=
  allowed start ∧ ∃ entry, bucket start ≠ bucket entry ∧ possible start entry ∧
    ReachWithin possible allowed entry finish

theorem singleton_one_per_bucket (bucket : V → Bucket) (x : V) :
    OneSourcePerBucket bucket (· = x) := by
  rintro a b rfl rfl _
  rfl

private theorem add_one_per_bucket {bucket : V → Bucket} {selected : V → Prop} {x : V}
    (independent : OneSourcePerBucket bucket selected)
    (outside : ∀ y, selected y → bucket x ≠ bucket y) :
    OneSourcePerBucket bucket (fun v => v = x ∨ selected v) := by
  rintro a b (rfl | first) (rfl | second) same
  · rfl
  · exact (outside b second same).elim
  · exact (outside a first same.symm).elim
  · exact independent a b first second same

theorem pair_one_per_bucket {bucket : V → Bucket} {x y : V} (outside : bucket x ≠ bucket y) :
    OneSourcePerBucket bucket (fun v => v = x ∨ v = y) :=
  add_one_per_bucket (singleton_one_per_bucket bucket y) (by rintro _ rfl; exact outside)

private theorem immediate_exit_directs {bucket : V → Bucket} {possible directed : V → V → Prop}
    {selected allowed : V → Prop} {start finish : V}
    (orientation : BucketOrientation bucket possible directed selected)
    (route : ImmediateExit bucket possible allowed start finish) :
    ReachWithin directed allowed start finish := by
  obtain ⟨keep, entry, outside, edge, rest⟩ := route
  exact reaches_after_immediate_exit orientation keep edge outside rest

variable [DecidableEq V] (query : ParallelQuery Value k)
variable {bucket : V → Bucket} {possible : V → V → Prop} {compatible : WorldTerms.Graph V → Prop}

abbrev ActiveVertices (j : V) : V → Prop :=
  fun x => x ≠ query.treatment ∧ (query.sourceAt x = none ∨ x = j)

def TwoRetainedTreatmentRows (graph : WorldTerms.Graph V) : Prop :=
  ∃ (x : V) (edge : graph.parent query.treatment x) (a b : Value query.treatment),
    a ≠ b ∧ HasTreatmentRow query edge a ∧ HasTreatmentRow query edge b

private theorem receiving_source_rows {graph : WorldTerms.Graph V} {v j : V} {source : Fin k}
    (parent : graph.parent query.treatment v)
    (receiving : ReceivingReach query graph.parent v)
    (sourcePath : ActiveSourceReach query graph.parent v j source)
    (different : query.hardReceiving ≠ query.hardSource source) :
    TwoRetainedTreatmentRows query graph :=
  ⟨v, parent, _, _, different, receiving_treatment_row query parent receiving,
    source_treatment_row query parent sourcePath.1 sourcePath.2.1 sourcePath.2.2⟩

private theorem two_source_rows {graph : WorldTerms.Graph V} {v j h : V} {source other : Fin k}
    (parent : graph.parent query.treatment v)
    (first : ActiveSourceReach query graph.parent v j source)
    (second : ActiveSourceReach query graph.parent v h other)
    (different : query.hardSource source ≠ query.hardSource other) :
    TwoRetainedTreatmentRows query graph :=
  ⟨v, parent, _, _, different, source_treatment_row query parent first.1 first.2.1 first.2.2,
    source_treatment_row query parent second.1 second.2.1 second.2.2⟩

omit [DecidableEq V] in
private theorem internal_path_without_treatment (connected : BucketConnected bucket possible)
    {a b : V} (outside : bucket query.treatment ≠ bucket a) (same : bucket a = bucket b) :
    ReachWithin possible (· ≠ query.treatment) a b :=
  (connected a b same).weaken (fun _ here eq => outside (eq ▸ here))

/-- Receiving/source conflict, with separate buckets or an active
mediator whose route exits its bucket immediately. -/
theorem receiving_source_conflict_retains_rows
    (choose : SelectedOrientations bucket possible compatible) {v j : V} {source : Fin k}
    (treatmentOutside : bucket query.treatment ≠ bucket v) (treatmentParent : possible query.treatment v)
    (receiving : ReceivingReach query possible v) (sourcePath : ActiveSourceReach query possible v j source)
    (different : query.hardReceiving ≠ query.hardSource source)
    (selectable : bucket v ≠ bucket j ∨ ImmediateExit bucket possible (ActiveVertices query j) j query.outcome) :
    ∃ graph, compatible graph ∧ TwoRetainedTreatmentRows query graph := by
  rcases selectable with outside | exit
  · obtain ⟨graph, admissible, orient⟩ := choose (fun x => x = v ∨ x = j) (pair_one_per_bucket outside)
    have edge := orient.outside query.treatment v v treatmentOutside rfl treatmentParent
    exact ⟨graph, admissible, receiving_source_rows query edge (selected_reachability orient (.inl rfl) receiving)
      ⟨sourcePath.1, selected_reachability orient (.inl rfl) sourcePath.2.1,
        selected_reachability orient (.inr rfl) sourcePath.2.2⟩ different⟩
  · obtain ⟨graph, admissible, orient⟩ := choose (· = v) (singleton_one_per_bucket bucket v)
    have edge := orient.outside query.treatment v v treatmentOutside rfl treatmentParent
    exact ⟨graph, admissible, receiving_source_rows query edge (selected_reachability orient rfl receiving)
      ⟨sourcePath.1, selected_reachability orient rfl sourcePath.2.1, immediate_exit_directs orient exit⟩ different⟩

private theorem distinct_terminal_bucket_from_one_terminal
    (choose : SelectedOrientations bucket possible compatible) (connected : BucketConnected bucket possible)
    {v j h : V} {source other : Fin k}
    (treatmentOutside : bucket query.treatment ≠ bucket v) (treatmentParent : possible query.treatment v)
    (same : bucket v = bucket j) (terminalBuckets : bucket j ≠ bucket h)
    (first : ActiveSourceReach query possible v j source)
    (second : ActiveSourceReach query possible v h other)
    (different : query.hardSource source ≠ query.hardSource other) :
    ∃ graph, compatible graph ∧ TwoRetainedTreatmentRows query graph := by
  obtain ⟨graph, admissible, orient⟩ := choose (fun x => x = j ∨ x = h) (pair_one_per_bucket terminalBuckets)
  have edge := orient.outside query.treatment v j treatmentOutside same treatmentParent
  have initial : ReachWithin possible (· ≠ query.treatment) j v :=
    internal_path_without_treatment query connected (fun eq => treatmentOutside (eq.trans same.symm)) same.symm
  exact ⟨graph, admissible, two_source_rows query edge
    ⟨first.1, ReachWithin.refl first.2.2.1.1, selected_reachability orient (.inl rfl) first.2.2⟩
    ⟨second.1, selected_reachability orient (.inl rfl) (initial.trans second.2.1),
      selected_reachability orient (.inr rfl) second.2.2⟩ different⟩

/-- Two differently labelled active source terminals in different
buckets can both be kept in one orientation. If the original child
shares one terminal's bucket, that terminal supplies the repeated rows. -/
theorem different_terminal_buckets_retain_rows
    (choose : SelectedOrientations bucket possible compatible) (connected : BucketConnected bucket possible)
    {v j h : V} {source other : Fin k}
    (treatmentOutside : bucket query.treatment ≠ bucket v) (treatmentParent : possible query.treatment v)
    (terminalBuckets : bucket j ≠ bucket h) (first : ActiveSourceReach query possible v j source)
    (second : ActiveSourceReach query possible v h other)
    (different : query.hardSource source ≠ query.hardSource other) :
    ∃ graph, compatible graph ∧ TwoRetainedTreatmentRows query graph := by
  classical
  by_cases sameFirst : bucket v = bucket j
  · exact distinct_terminal_bucket_from_one_terminal query choose connected treatmentOutside treatmentParent
      sameFirst terminalBuckets first second different
  by_cases sameSecond : bucket v = bucket h
  · exact distinct_terminal_bucket_from_one_terminal query choose connected treatmentOutside treatmentParent
      sameSecond (Ne.symm terminalBuckets) second first (Ne.symm different)
  have valid : OneSourcePerBucket bucket (fun x => x = v ∨ x = j ∨ x = h) :=
    add_one_per_bucket (pair_one_per_bucket terminalBuckets) (by
      rintro _ (rfl | rfl)
      · exact sameFirst
      · exact sameSecond)
  obtain ⟨graph, admissible, orient⟩ := choose _ valid
  have edge := orient.outside query.treatment v v treatmentOutside rfl treatmentParent
  exact ⟨graph, admissible, two_source_rows query edge
    ⟨first.1, selected_reachability orient (.inl rfl) first.2.1,
      selected_reachability orient (.inr (.inl rfl)) first.2.2⟩
    ⟨second.1, selected_reachability orient (.inl rfl) second.2.1,
      selected_reachability orient (.inr (.inr rfl)) second.2.2⟩ different⟩

/-- Two active terminals can share a bucket when the first has an
immediate exit. Select the other mediator and keep that exit unchanged. -/
theorem same_terminal_bucket_with_immediate_exit_retains_rows
    (choose : SelectedOrientations bucket possible compatible) (connected : BucketConnected bucket possible)
    {v j h : V} {source other : Fin k}
    (treatmentOutside : bucket query.treatment ≠ bucket v) (treatmentParent : possible query.treatment v)
    (terminalBuckets : bucket j = bucket h) (first : ActiveSourceReach query possible v j source)
    (second : ActiveSourceReach query possible v h other)
    (different : query.hardSource source ≠ query.hardSource other)
    (exit : ImmediateExit bucket possible (ActiveVertices query j) j query.outcome) :
    ∃ graph, compatible graph ∧ TwoRetainedTreatmentRows query graph := by
  classical
  by_cases same : bucket v = bucket h
  · obtain ⟨graph, admissible, orient⟩ := choose (· = h) (singleton_one_per_bucket bucket h)
    have edge := orient.outside query.treatment v h treatmentOutside same treatmentParent
    have firstPath := internal_path_without_treatment query connected
      (fun eq => treatmentOutside (eq.trans same.symm)) terminalBuckets.symm
    exact ⟨graph, admissible, two_source_rows query edge
      ⟨first.1, selected_reachability orient rfl firstPath, immediate_exit_directs orient exit⟩
      ⟨second.1, ReachWithin.refl second.2.2.1.1, selected_reachability orient rfl second.2.2⟩ different⟩
  · obtain ⟨graph, admissible, orient⟩ := choose (fun x => x = v ∨ x = h) (pair_one_per_bucket same)
    have edge := orient.outside query.treatment v v treatmentOutside rfl treatmentParent
    exact ⟨graph, admissible, two_source_rows query edge
      ⟨first.1, selected_reachability orient (.inl rfl) first.2.1, immediate_exit_directs orient exit⟩
      ⟨second.1, selected_reachability orient (.inl rfl) second.2.1,
        selected_reachability orient (.inr rfl) second.2.2⟩ different⟩

#print axioms receiving_source_conflict_retains_rows
#print axioms different_terminal_buckets_retain_rows
#print axioms same_terminal_bucket_with_immediate_exit_retains_rows

end CtfLean.PAGParallelOrientedRows
