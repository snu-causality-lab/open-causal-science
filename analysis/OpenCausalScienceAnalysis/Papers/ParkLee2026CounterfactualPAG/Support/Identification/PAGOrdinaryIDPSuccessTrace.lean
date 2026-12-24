import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGOrdinaryIDPFailureTrace

/-! The successful structural branches of Algorithm 1's Identify. -/

namespace CtfLean.PAGOrdinaryIDPSuccessTrace

open BowDownward PAGOrdinaryActualBucketRemoval PAGOrdinaryBoundaryRemoval
open PAGOrdinaryIDPFailureTrace

variable {V Bucket : Type} [DecidableEq V] [DecidableEq Bucket]

inductive IdentifySuccessTrace (reference : Diagram V) (bucket : V → Bucket) :
    Finset V → Finset V → Prop where
  | base_empty (current : Finset V) : IdentifySuccessTrace reference bucket current ∅
  | base_equal (current : Finset V) : IdentifySuccessTrace reference bucket current current
  | removed {current target : Finset V} {v : V} :
      target.Nonempty → target ⊂ current → v ∈ current → v ∉ target → IsWhole bucket target →
      Eligible reference current (bucketIn current bucket v) →
      IdentifySuccessTrace reference bucket (current \ bucketIn current bucket v) target →
      IdentifySuccessTrace reference bucket current target
  | decomposed {current target : Finset V} {v : V} :
      target.Nonempty → target ⊂ current → v ∈ target →
      noAvailableRemoval reference bucket current target →
      region reference bucket target (bucketIn target bucket v) ⊂ target →
      (∀ child, child ∈ subtargets reference bucket target v →
        IdentifySuccessTrace reference bucket current child) →
      IdentifySuccessTrace reference bucket current target

end CtfLean.PAGOrdinaryIDPSuccessTrace
