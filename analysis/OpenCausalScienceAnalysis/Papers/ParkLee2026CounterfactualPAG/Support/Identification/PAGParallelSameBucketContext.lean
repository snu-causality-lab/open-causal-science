import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelContextEvent
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelOrientedRows

/-! With one retained block per variable, possible treatment children
in the same retained bucket have one common hard treatment label. -/

namespace CtfLean.PAGParallelSameBucketContext

open WorldTerms IntrinsicSinks PAGParallelAncestry PAGParallelOccurrences
open PAGParallelRefinement PAGParallelSharedBlocks PAGParallelQuotientSupport
open PAGParallelContextEvent PAGParallelOrientedRows

variable {V Bucket : Type} {Name : V → Type} [DecidableEq V] {k : Nat} {B : V → Type}
variable (query : ParallelQuery Name k) (bucket : V → Bucket) (possible : V → V → Prop)

private theorem source_world_bucket_walk {source : Fin k} {x y : V}
    (away : bucket y ≠ bucket query.treatment)
    (path : ReachWithin possible (fun v => bucket v = bucket y) y x) :
    let own := fun v (hv : bucket v = bucket y) =>
      (⟨source.castSucc, source_unassigned query source (fun same => away (hv.symm.trans (congrArg bucket same)))⟩ :
        Available query.plan v)
    Walk (rawEdge possible) ⟨y, own y rfl⟩ ⟨x, own x path.target⟩ := by
  let own := fun v (hv : bucket v = bucket y) =>
    (⟨source.castSucc, source_unassigned query source (fun same => away (hv.symm.trans (congrArg bucket same)))⟩ :
      Available query.plan v)
  change Walk (rawEdge possible) ⟨y, own y rfl⟩ ⟨x, own x path.target⟩
  obtain ⟨present, walk⟩ := path
  induction walk with
  | refl => exact .refl _
  | @tail prev last before step ih =>
    exact .tail ih ⟨step.1, resolved_when_unassigned (own prev
      (show ReachWithin possible (fun v => bucket v = bucket y) y prev from ⟨present, before⟩).target).property⟩

private theorem source_label_extends_in_bucket
    (blocks : Blocks query.plan B) (stable : StableSignatures blocks possible)
    (connected : BucketConnected bucket possible)
    (retained : Finset V) (reps : RetainedRepresentatives query blocks possible retained)
    {x y : V} (keptX : x ∈ retained) (keptY : y ∈ retained)
    (same : bucket x = bucket y) (away : bucket y ≠ bucket query.treatment)
    (parentY : possible query.treatment y) {source : Fin k}
    (fromSource : (reps.representative x keptX).val = source.castSucc) :
    hardLabel query (reps.representative y keptY).val = hardLabel query source.castSucc := by
  have route := connected y x same.symm
  let sourceY : Available query.plan y :=
    ⟨source.castSucc, source_unassigned query source (fun eq => away (congrArg bucket eq))⟩
  let sourceX : Available query.plan x :=
    ⟨source.castSucc, source_unassigned query source (fun eq => away (same.symm.trans (congrArg bucket eq)))⟩
  have raw : Walk (rawEdge possible) ⟨y, sourceY⟩ ⟨x, sourceX⟩ :=
    source_world_bucket_walk query bucket possible away route
  have maps {left right : Copy query.plan} (walk : Walk (rawEdge possible) left right) :
      Walk (quotientEdge blocks possible) (commonBlock blocks left) (commonBlock blocks right) := by
    induction walk with
    | refl => exact .refl _
    | tail _ step ih => exact .tail ih ⟨_, _, step, rfl, rfl⟩
  have sameCopy : reps.representative x keptX = sourceX := Subtype.ext fromSource
  have keepX := reps.representative_retained x keptX
  rw [sameCopy] at keepX
  have keepY : RetainedCopy query blocks possible ⟨y, sourceY⟩ := (maps raw).trans keepX
  have sameBlock := reps.unique y (reps.representative y keptY) sourceY
    (reps.representative_retained y keptY) keepY
  have labels := stable y (reps.representative y keptY) sourceY sameBlock query.treatment parentY
  unfold inputSignature at labels
  rw [treatment_resolves_to_label query, treatment_resolves_to_label query] at labels
  exact Sum.inl.inj labels

private theorem world_cases (world : Fin (k + 1)) :
    world = Fin.last k ∨ ∃ source : Fin k, world = source.castSucc := by
  induction world using Fin.lastCases with
  | last => exact .inl rfl
  | cast source => exact .inr ⟨source, rfl⟩

set_option maxHeartbeats 1000000 in
theorem same_bucket_children_have_same_retained_label
    (blocks : Blocks query.plan B) (stable : StableSignatures blocks possible)
    (connected : BucketConnected bucket possible)
    (retained : Finset V) (reps : RetainedRepresentatives query blocks possible retained)
    {x y : V} (keptX : x ∈ retained) (keptY : y ∈ retained)
    (same : bucket x = bucket y) (away : bucket y ≠ bucket query.treatment)
    (parentX : possible query.treatment x) (parentY : possible query.treatment y) :
    hardLabel query (reps.representative x keptX).val = hardLabel query (reps.representative y keptY).val := by
  rcases world_cases (reps.representative x keptX).val with receiverX | ⟨source, fromSource⟩
  · rcases world_cases (reps.representative y keptY).val with receiverY | ⟨source, byY⟩
    · rw [receiverX, receiverY]
    · have notTreatment : bucket x ≠ bucket query.treatment := fun eq => away (same.symm.trans eq)
      rw [source_label_extends_in_bucket query bucket possible blocks stable connected retained reps
        keptY keptX same.symm notTreatment parentX byY, byY]
  · rw [source_label_extends_in_bucket query bucket possible blocks stable connected retained reps
      keptX keptY same away parentY fromSource, fromSource]

#print axioms same_bucket_children_have_same_retained_label

end CtfLean.PAGParallelSameBucketContext
