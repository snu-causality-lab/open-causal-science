import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.JointConditionI
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointProjectionObservedSupport

namespace NPAdjustment.JointConditionIObserved

open CtfLean.BowDownward
open NPAdjustment.JointOutcomeBoundary NPAdjustment.JointBoundaryPaths
open NPAdjustment.OrdinaryProjectionAdapter (projection)
open NPAdjustment.JointProjectionObservedSupport

variable {V : Type}

def observedFailure (edge : Rel V) (observed sources : V → Prop) (target : V) : Prop :=
  let p := projection edge observed
  ∃ (n w : V) (inside : List V) (selected : V → Prop),
    (∀ v, selected v → observed v) ∧
    JointConditionI.excluded p sources target n ∧ roots p sources target w ∧
    ColliderPath (properBackdoor p sources target) (rungeColliders p sources target) n true w true inside ∧
    valid p sources target selected ∧ selected n ∧ ∀ v ∈ inside, selected v

/-- With the latent projection represented on the full vertex type,
Condition I quantifies over observed witness sets without changing its result. -/
theorem passes_iff_no_observed_failure (edge : Rel V) (observed sources : V → Prop) (target : V) :
    JointConditionI.passes (projection edge observed) sources target ↔
      ¬ observedFailure edge observed sources target := by
  constructor
  · intro noFailure
    rintro ⟨n, w, inside, selected, _, excluded, root, path, adjusts, selectedN, allSelected⟩
    exact noFailure ⟨n, w, inside, selected, excluded, root, path, adjusts, selectedN, allSelected⟩
  · intro noObserved
    rintro ⟨n, w, inside, selected, excluded, root, path, adjusts, selectedN, allSelected⟩
    have seen := collider_path_observed (backdoor_supported (projection_supported edge observed)) path
    exact noObserved ⟨n, w, inside, (fun v => selected v ∧ observed v), fun _ h => h.2,
      excluded, root, path, projected_valid_trim adjusts, ⟨selectedN, seen.1⟩,
      fun v hv => ⟨allSelected v hv, seen.2.2 v hv⟩⟩

end NPAdjustment.JointConditionIObserved

#print axioms NPAdjustment.JointConditionIObserved.passes_iff_no_observed_failure
