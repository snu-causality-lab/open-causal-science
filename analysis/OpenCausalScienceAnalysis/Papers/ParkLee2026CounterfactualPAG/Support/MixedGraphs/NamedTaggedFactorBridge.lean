import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.NamedTaggedCartesian
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.EventFactorCoarsening

/-! Cast the symbolic partition to the relevant actual response-table
vertices, preserving its parts and its bidirected merges. -/

namespace CtfLean.NamedTaggedFactorBridge

open WorldTerms Congruence FiniteExogenous
open NamedTaggedTransport NamedTaggedWitnesses NamedTaggedCartesian
open NormalizedHypergraph ResponseEventRelevance CartesianPartitions BidirectedCartesianMerge

variable {V : Type} [Fintype V] [DecidableEq V] {Name Value : V → Type} {graph : Graph V}
variable (atoms : List (TermAtom Name graph)) (names : (x : V) → Name x → Value x)

local notation "Selected" => chooseForcedValue atoms
local notation "Event" => actualEvent atoms names
local notation "Active" => normalVariables Selected

omit [DecidableEq V] in
theorem active_eq_actual_relevant (consistent : ¬ Inconsistent atoms)
    (embed : TagEmbedding atoms Value) (preserves : PreservesNames names embed) :
    Active = relevantVertices Event := by
  ext v
  rw [mem_normalVariables, mem_relevantVertices]
  exact normalUses_iff_actual_relevant names embed preserves consistent Selected
    (chooseForcedValue_correct consistent) v

omit [Fintype V] in
private theorem finest_copy {active target : Finset V} (same : active = target)
    (finest : Finpartition active)
    (holds : Cartesian (EventFactorCoarsening.projectedEvent Event active) finest)
    (minimal : ∀ other, Cartesian (EventFactorCoarsening.projectedEvent Event active) other →
      finest ≤ other) :
    Cartesian (EventFactorCoarsening.projectedEvent Event target) (finest.copy same) ∧
      ∀ other, Cartesian (EventFactorCoarsening.projectedEvent Event target) other →
        finest.copy same ≤ other := by
  subst target
  exact ⟨holds, minimal⟩

omit [Fintype V] in
private theorem merge_copy {active target : Finset V} (partition : Finpartition active)
    (same : active = target) (bidirected : V → V → Prop) :
    (merge partition bidirected).copy same = merge (partition.copy same) bidirected := by
  subst target
  rfl

theorem symbolic_finest_of_actual_event (consistent : ¬ Inconsistent atoms)
    (embed : TagEmbedding atoms Value) (preserves : PreservesNames names embed)
    (bidirected : V → V → Prop) :
    ∃ finest : Finpartition (relevantVertices Event),
      Cartesian (EventFactorCoarsening.projectedEvent Event (relevantVertices Event)) finest ∧
      (∀ other, Cartesian (EventFactorCoarsening.projectedEvent Event (relevantVertices Event)) other →
        finest ≤ other) ∧
      (merge finest bidirected).parts = (merge (components Selected) bidirected).parts := by
  let same := active_eq_actual_relevant atoms names consistent embed preserves
  let base := components Selected
  obtain ⟨cartesian, minimal⟩ := symbolic_components_finest atoms names consistent embed preserves
  obtain ⟨actualCartesian, actualMinimal⟩ := finest_copy atoms names same base cartesian minimal
  refine ⟨base.copy same, actualCartesian, actualMinimal, ?_⟩
  rw [← merge_copy]
  rfl

#print axioms active_eq_actual_relevant
#print axioms symbolic_finest_of_actual_event

end CtfLean.NamedTaggedFactorBridge
