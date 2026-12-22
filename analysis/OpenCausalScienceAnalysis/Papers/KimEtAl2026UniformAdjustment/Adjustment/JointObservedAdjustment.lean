import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointProjectionHiddenForbidden
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointProjectionObservedSupport
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.JointAdjustmentCandidates

namespace NPAdjustment.JointObservedAdjustment

open CtfLean.BowDownward CtfLean.MSeparation
open NPAdjustment.SetEndpointAugmentation NPAdjustment.JointOutcomeBoundary NPAdjustment.JointAdjustmentCandidates
open NPAdjustment.OrdinaryProjectionAdapter (dag projection ordinary_projection_connection_iff)
open NPAdjustment.ProjectionForbiddenWitness (projected_ancestral_full)
open NPAdjustment.JointProjectionRoutes (hidden_tail_ancestor observed_causal_node_iff)
open NPAdjustment.JointProjectionHiddenForbidden NPAdjustment.JointProjectionObservedSupport

variable {V : Type}

/-- Transfer an ordinary set-endpoint conditional-independence query with
observed inputs between the full DAG and its projection. -/
theorem separated_projection_iff {edge : Rel V} {observed sources selected : V → Prop} {target : V}
    (rank : V → Nat) (ranked : ∀ {x y}, edge x y → rank x < rank y)
    (seenSources : ∀ a, sources a → observed a) (seenTarget : observed target)
    (seenSelected : ∀ v, selected v → observed v) (targetNotSource : ¬ sources target)
    (sourcesNotSelected : ∀ a, sources a → ¬ selected a) :
    separated (projection edge observed) sources target selected ↔ separated (dag edge) sources target selected := by
  have pair (a : V) (ha : sources a) :
      MSeparated (projection edge observed) selected a target ↔ MSeparated (dag edge) selected a target :=
    not_congr (ordinary_projection_connection_iff rank ranked (seenSources a ha) seenTarget
      (fun equal => targetNotSource (equal ▸ ha)) seenSelected (sourcesNotSelected a ha))
  exact ⟨fun projected a ha => (pair a ha).mp (projected a ha), fun full a ha => (pair a ha).mpr (full a ha)⟩

theorem projected_irrefl {edge : Rel V} {observed : V → Prop}
    (rank : V → Nat) (ranked : ∀ {x y}, edge x y → rank x < rank y) :
    ∀ v, ¬ (projection edge observed).directed v v := by
  rintro v ⟨_, _, u, first, tail⟩
  have weak : rank u ≤ rank v := NPAdjustment.ConditionII.ancestor_rank_le
    (g := dag edge) (rank := rank) (fun {_ _} e => ranked e) (hidden_tail_ancestor tail)
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (ranked first) weak)

/-- The Runge and SSR candidates computed on the projection are observed
valid adjustment sets in the full graph. -/
theorem projected_candidates_full_valid {edge : Rel V} {observed sources base : V → Prop} {target : V}
    (rank : V → Nat) (ranked : ∀ {x y}, edge x y → rank x < rank y)
    (different : ¬ sources target) (targetRoot : roots (dag edge) sources target target)
    (priorValid : valid (dag edge) sources target base) (seenSources : ∀ a, sources a → observed a)
    (seenTarget : observed target) (seenBase : ∀ v, base v → observed v) :
    let p := projection edge observed
    valid (dag edge) sources target (runge p sources target) ∧
      valid (dag edge) sources target (ssr p sources target) := by
  let p := projection edge observed
  have projBase := (adjustment_validity_projection_iff rank ranked different priorValid seenSources
    seenTarget seenBase).mp priorValid
  have projRoot : roots p sources target target :=
    (observed_causal_node_iff seenSources seenTarget seenTarget).mpr targetRoot
  have irrefl : ∀ v, ¬ p.directed v v := projected_irrefl rank ranked
  exact ⟨(adjustment_validity_projection_iff rank ranked different priorValid seenSources seenTarget
      (fun _ => runge_observed)).mpr (runge_valid irrefl different projRoot projBase),
    (adjustment_validity_projection_iff rank ranked different priorValid seenSources seenTarget
      (fun _ => ssr_observed)).mpr (ssr_valid irrefl different projRoot projBase)⟩

end NPAdjustment.JointObservedAdjustment

#print axioms NPAdjustment.JointObservedAdjustment.separated_projection_iff
#print axioms NPAdjustment.JointObservedAdjustment.projected_candidates_full_valid
