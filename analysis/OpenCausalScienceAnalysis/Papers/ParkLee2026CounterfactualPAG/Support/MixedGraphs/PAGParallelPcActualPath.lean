import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelSelectedPcSource

/-! A simple pc path over distinct buckets is retained with the same
interior vertices in one actual standard MAG. -/

namespace CtfLean.PAGParallelPcActualPath

open BowDownward LatentProjection MSeparation LEGMarkSelection
open LoyalMAGCompletion LoyalHeadSaturatedPaths PAGRootedCompletion
open PAGStandardAugmentation PAGParallelSelectedPcSource PAGParallelBucketPcPaths
open PAGParallelPrefixPc PAGParallelOrientedRows PAGBucketReachability PAGBucketElimination
open PAGParallelAncestry PAGParallelActiveRoutes SelectedBucketInvisibleArrow
open InvisibleMAGBow IntrinsicSinks

variable {V Bucket : Type} {reference : Diagram V} {bucket : V → Bucket}

inductive ActualPcPath (mag : Diagram V) (active : V → Prop) :
    V → Bool → V → Bool → List V → Prop
  | single : ActualPcIncidence mag s a t b → ActualPcPath mag active s a t b []
  | prepend : ActualPcIncidence mag s a x true → active x → ActualPcPath mag active x true t b middle →
      ActualPcPath mag active s a t b (x :: middle)

private theorem transfer_selected_path {mag : Diagram V} {inside active selected : V → Prop}
    {s t : V} {a b : Bool} {middle : List V}
    (path : BucketPcPath reference bucket inside s a t b middle)
    (marks : ∀ p x a b, selected p → selected x → PcIncidence reference p a x b →
      ActualPcIncidence mag p a x b) (activeSelected : ∀ x, selected x → inside x → active x)
    (allSelected : ∀ x, x ∈ pathVertices s t middle → selected x) :
    ActualPcPath mag active s a t b middle := by
  induction path with
  | single _ edge =>
    exact .single (marks _ _ _ _ (allSelected _ (by simp [pathVertices]))
      (allSelected _ (by simp [pathVertices])) edge)
  | prepend _ _ _ edge admitted _ ih =>
    have selectedStart := allSelected _ List.mem_cons_self
    have selectedNext := allSelected _ (List.mem_cons_of_mem _ List.mem_cons_self)
    exact .prepend (marks _ _ _ _ selectedStart selectedNext edge) (activeSelected _ selectedNext admitted)
      (ih (fun x member => allSelected x (List.mem_cons_of_mem _ member)))

set_option maxHeartbeats 1200000 in
theorem one_standard_MAG_realizes_retained_pc_path [DecidableEq V] [Fintype V]
    (refMAG : BaseMAG reference)
    (membership : BucketMarks reference bucket)
    (simplicial : TwoSimplicialVertices bucket (possibleParent reference))
    (rank : Bucket → Nat)
    (forward : ∀ p x, possibleParent reference p x → bucket p ≠ bucket x → rank (bucket p) < rank (bucket x))
    (incoming : UniformIncoming bucket (possibleParent reference))
    (spouseInvariant : UniformOutsideSpouses bucket (headSaturated reference))
    {inside : V → Prop} {treatment outcome s t : V} {middle : List V}
    (support : ∀ x, inside x → ReachWithin (possibleParent reference) (· ≠ treatment) x outcome)
    (left : inside s) (right : inside t)
    (path : BucketPcPath reference bucket inside s false t false middle) :
    ∃ (graph : WorldTerms.Graph V) (mag : Diagram V),
      BaseMAG mag ∧ MarkovEquivalent mag reference ∧ graph.parent = mag.directed ∧
      ReachWithin graph.parent (· ≠ treatment) s outcome ∧
      ReachWithin graph.parent (· ≠ treatment) t outcome ∧
      ActualPcPath mag (fun x => ReachWithin graph.parent (· ≠ treatment) x outcome) s false t false middle := by
  have finite : FiniteExogenous.Enumerated V := ⟨(Finset.univ : Finset V).toList, by simp⟩
  have complete := LEGSeedFromPAG.valid_circle_completion refMAG finite
  have choose := standard_orientations_of_bucket_marks refMAG complete membership simplicial rank forward incoming
  let selected : V → Prop := fun x => x ∈ pathVertices s t middle
  have permitted : OneSourcePerBucket bucket selected := path_selects_one_source_per_bucket path
  obtain ⟨graph, standard, orientation⟩ := choose selected permitted
  obtain ⟨circles, valid, equivalent, parents⟩ := standard
  let mag := completeWith reference circles
  have direct : graph.parent = mag.directed := funext fun p => funext fun x => propext (parents p x)
  have orientationMAG : BucketOrientation bucket (possibleParent reference) mag.directed selected := by
    rw [← direct]
    exact orientation
  have active (x : V) (selectedX : selected x) (insideX : inside x) :=
    selected_reachability orientation selectedX (support x insideX)
  have tSelected : selected t := by simp [selected, pathVertices]
  exact ⟨graph, mag, valid, MarkovEquivalent.symm equivalent, direct, active s List.mem_cons_self left,
    active t tSelected right,
    transfer_selected_path path
      (fun _ _ _ _ l r edge =>
        selected_pc_incidence refMAG membership spouseInvariant valid equivalent orientationMAG l r edge)
      active (fun _ picked => picked)⟩

#print axioms one_standard_MAG_realizes_retained_pc_path

end CtfLean.PAGParallelPcActualPath
