import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGStalledIDPSourceChoice
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelPcActualPath

/-! The selected target nodes of the stalled frame retain their
paths to the latest target source in a single standard MAG. -/

namespace CtfLean.PAGStalledSelectedInnerPaths

open BowDownward LatentProjection MSeparation LoyalMAGCompletion LoyalHeadSaturatedPaths
open PAGRootedCompletion PAGStandardAugmentation PAGParallelPrefixPc
open PAGParallelBucketPcPaths PAGParallelSelectedPcSource PAGParallelPcActualPath
open PAGBucketReachability PAGStalledIDPSourceChoice SelectedBucketInvisibleArrow

open private first_edge_into_latest_bucket from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGStalledIDPSourceChoice

variable {V Bucket : Type} {reference : Diagram V} {bucket : V → Bucket}

private theorem move_pc_start (uniform : UniformPcHead reference bucket) {s s' t : V}
    {a b : Bool} (different : bucket s ≠ bucket t)
    (mayMove : s = s' ∨ (a = true ∧ bucket s = bucket s'))
    (edge : PcIncidence reference s a t b) : PcIncidence reference s' a t b := by
  rcases mayMove with rfl | ⟨rfl, near⟩
  · exact edge
  · exact PcIncidence.reverse (uniform t s s' b (Ne.symm different) near (PcIncidence.reverse edge))

set_option maxHeartbeats 1200000 in
private theorem selected_path_to_same_endpoint
    {current target : Finset V} {root : V} {selected : V → Prop}
    (frame : StalledFrame reference bucket current target)
    (choices : SourceChoices reference bucket current target root selected)
    (uniform : UniformPcHead reference bucket) {mag : Diagram V}
    (moves : ∀ p x a b, selected p → selected x →
      PcIncidence reference p a x b → ActualPcIncidence mag p a x b)
    {s t : V} {a b : Bool} {middle : List V}
    (path : BucketPcPath reference bucket (· ∈ target) s a t b middle)
    (targetSelected : selected t) {s' : V} (startSelected : selected s')
    (canMove : s = s' ∨ (a = true ∧ bucket s = bucket s')) :
    ∃ actualMiddle, ActualPcPath mag (fun x => selected x ∧ x ∈ target) s' a t b actualMiddle := by
  induction path generalizing s' with
  | single distinct edge =>
    exact ⟨[], .single (moves _ _ _ _ startSelected targetSelected (move_pc_start uniform distinct canMove edge))⟩
  | @prepend s x t middle a b distinct _ _ edge insideX _ ih =>
    obtain ⟨chosen, selectedChoice, same⟩ := choices.represented x (frame.strict.subset insideX)
    have insideChoice := frame.wholeTarget x chosen insideX same.symm
    have replaced := uniform s x chosen a distinct same.symm edge
    have stillApart : bucket s ≠ bucket chosen := fun equal => distinct (equal.trans same)
    have first := move_pc_start uniform stillApart canMove replaced
    obtain ⟨rest, remaining⟩ := ih (s' := chosen) targetSelected selectedChoice (.inr ⟨rfl, same.symm⟩)
    exact ⟨chosen :: rest, .prepend (moves _ _ _ _ startSelected selectedChoice first)
      ⟨selectedChoice, insideChoice⟩ remaining⟩

/-- The paths use only selected inner sources. The anchor has a
head on each path, and the same orientation serves every endpoint. -/
theorem selected_inner_sources_keep_pc_paths_in_same_standard_MAG
    {current target : Finset V} {root : V} {selected : V → Prop}
    (frame : StalledFrame reference bucket current target)
    (choices : SourceChoices reference bucket current target root selected)
    (referenceMAG : BaseMAG reference) (membership : BucketMarks reference bucket)
    (uniform : UniformPcHead reference bucket)
    (spouses : UniformOutsideSpouses bucket (headSaturated reference))
    (rank : Bucket → Nat)
    (ptOrder : ∀ p x, possibleParent reference p x →
      bucket p ≠ bucket x → rank (bucket p) < rank (bucket x))
    (latest : ∀ x ∈ target, rank (bucket x) ≤ rank (bucket root))
    {circles : Diagram V} (standard : BaseMAG (completeWith reference circles))
    (equiv : MarkovEquivalent reference (completeWith reference circles))
    (orientation : BucketOrientation bucket (possibleParent reference)
      (completeWith reference circles).directed selected) :
    ∀ x, selected x → x ∈ target → x ≠ root →
      ∃ middle, ActualPcPath (completeWith reference circles) (fun v => selected v ∧ v ∈ target)
        root true x false middle := by
  intro x selectedX inside other
  have different : bucket root ≠ bucket x := fun equal =>
    other (choices.onePerBucket root x choices.rootIsLatestSource selectedX equal).symm
  obtain ⟨_, _, equal | ⟨_, path⟩⟩ := choices.innerPc x selectedX inside
  · exact (other equal.symm).elim
  obtain ⟨_, shortened⟩ := pc_path_has_distinct_bucket_representatives membership uniform path different
  have incoming := first_edge_into_latest_bucket rank ptOrder latest inside shortened
  exact selected_path_to_same_endpoint frame choices uniform
    (fun _ _ _ _ left right edge => selected_pc_incidence referenceMAG membership spouses standard equiv orientation
      left right edge) incoming selectedX choices.rootIsLatestSource (.inl rfl)

#print axioms selected_inner_sources_keep_pc_paths_in_same_standard_MAG

end CtfLean.PAGStalledSelectedInnerPaths
