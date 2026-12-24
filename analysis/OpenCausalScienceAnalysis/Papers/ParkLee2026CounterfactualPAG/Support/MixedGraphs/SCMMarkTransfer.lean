import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ProjectionMConnection
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.MixedGraphs.ObservedProjection

/-! Transfer a single legitimate MAG mark change to the original full SCM.
The shared exogenous state and the original structural responses are retained. -/

namespace CtfLean.SCMMarkTransfer

open WorldTerms HiddenElimination ObservedProjection
open BowDownward LatentProjection MaximalProjectionCompletion MAGMarkExtension MSeparation ProjectionMConnection

universe v w
variable {Full Root : Type} {Value : Full → Type v} {RootValue : Root → Type w}
variable {graph : Graph Full}

theorem ordinary_projection_acyclic (scm : RootSCM Value RootValue graph)
    (visible : Full → Prop) : Acyclic (ordinaryProjection scm visible) := by
  intro x y arrow opposite
  let obsGraph := observedGraph graph visible
  have forward : obsGraph.rank x < obsGraph.rank y := obsGraph.parentBefore arrow
  have backward : obsGraph.rank y ≤ obsGraph.rank x :=
    ancestor_rank_le obsGraph.rank (fun edge => obsGraph.parentBefore edge) opposite
  exact Nat.not_le_of_lt forward backward

/-- Preserve the whole response function while moving to the target MAG.
The direct old-to-projected m-connection theorem supplies the separation step. -/
theorem one_mark_transfer (scm : RootSCM Value RootValue graph)
    (visible : Full → Prop) {n m : Diagram (Observed visible)} {a b : Observed visible}
    (projection : ProjectsTo (ordinaryProjection scm visible) n) (target : BaseMAG m)
    (change : ChangesMark n m a b)
    (equivalent : MarkovEquivalent n m) :
    ∃ noReverse : ¬ Ancestor graph.parent b.val a.val,
      ProjectsTo (ordinaryProjection (withInactiveArrow scm a.val b.val noReverse) visible) m ∧
        (∀ state hard x, runHard (withInactiveArrow scm a.val b.val noReverse).toModel state hard x =
          runHard scm.toModel state hard x) := by
  have notReverseObserved :=
    ((projection.bidirected a b).mpr change.before).2.2
  have noReverse : ¬ Ancestor graph.parent b.val a.val := fun reverse =>
    notReverseObserved ((observed_ancestry_iff_full visible b a).mpr reverse)
  have nextProjection := (one_mark_extension_direct (ordinary_projection_acyclic scm visible)
    projection target change equivalent).2
  let after := ordinaryProjection (withInactiveArrow scm a.val b.val noReverse) visible
  let added := addDirected (ordinaryProjection scm visible) a b
  have sameDirected : after.directed = added.directed :=
    funext fun s => funext fun t =>
      propext (inactive_observed_arrow_projection scm visible a b noReverse s t).1
  have sameBidirected : after.bidirected = added.bidirected :=
    funext fun s => funext fun t =>
      propext (inactive_observed_arrow_projection scm visible a b noReverse s t).2
  have sameProjection : after = added := by
    refine (show Diagram.mk after.directed after.bidirected =
        Diagram.mk added.directed added.bidirected from ?_)
    rw [sameDirected, sameBidirected]
  refine ⟨noReverse, ?_, inactive_arrow_preserves_hard scm a.val b.val noReverse⟩
  change ProjectsTo after m
  rw [sameProjection]
  exact nextProjection

/-- A finite sequence of bidirected-to-directed changes within one
Markov equivalence class. The choice of a LEG is external to this relation. -/
inductive MarkSequence {V : Type} : Diagram V → Diagram V → Prop where
  | same (g : Diagram V) : MarkSequence g g
  | step {first next last : Diagram V} {a b : V} :
      BaseMAG next → ChangesMark first next a b → MarkovEquivalent first next →
      MarkSequence next last → MarkSequence first last

theorem sequence_transfer (scm : RootSCM Value RootValue graph)
    (visible : Full → Prop) {n m : Diagram (Observed visible)}
    (projection : ProjectsTo (ordinaryProjection scm visible) n)
    (sequence : MarkSequence n m) :
    ∃ (finalGraph : Graph Full) (final : RootSCM Value RootValue finalGraph),
      ProjectsTo (ordinaryProjection final visible) m ∧
        (∀ state hard x, runHard final.toModel state hard x = runHard scm.toModel state hard x) := by
  induction sequence generalizing graph with
  | same _ => exact ⟨graph, scm, projection, fun _ _ _ => rfl⟩
  | @step first next last a b target change equivalent tail ih =>
    obtain ⟨noReverse, nextProjection, same⟩ :=
      one_mark_transfer scm visible projection target change equivalent
    let nextModel := withInactiveArrow scm a.val b.val noReverse
    obtain ⟨finalGraph, final, finalProjection, preserved⟩ := ih nextModel nextProjection
    exact ⟨finalGraph, final, finalProjection, fun state hard x =>
      (preserved state hard x).trans (same state hard x)⟩

#print axioms ordinary_projection_acyclic
#print axioms one_mark_transfer
#print axioms sequence_transfer

end CtfLean.SCMMarkTransfer
