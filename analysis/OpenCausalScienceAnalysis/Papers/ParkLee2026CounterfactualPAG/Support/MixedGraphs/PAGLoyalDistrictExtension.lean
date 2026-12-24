import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.VerifiedLoyalMAGExistence
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.LEGRanking
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ClosestPathActivation

/-! A graph-only lift from an arbitrary compatible ADMG to a loyal
orientation adds arrows and preserves its original spouse relation. -/

namespace CtfLean.PAGLoyalDistrictExtension

open BowDownward LatentProjection MaximalProjectionCompletion MAGMarkExtension ProjectionMConnection
open MSeparation LEGMarkSelection LEGMarkSchedule SCMMarkTransfer LEGRanking ClosestPathActivation
open LEGResponseRepresentation FiniteExogenous VerifiedLoyalMAGExistence

variable {V : Type}

theorem compatible_mark_sequence_preserves_spouses {old new : Diagram V}
    (sequence : MarkSequence old new) {source : Diagram V}
    (compatible : CompatibleWith old source) :
    ∃ extended, CompatibleWith new extended ∧ extended.bidirected = source.bidirected := by
  induction sequence generalizing source with
  | same _ => exact ⟨source, compatible, rfl⟩
  | @step first next last a b target change equivalent rest ih =>
    obtain ⟨acyclic, induced⟩ := one_mark_extension_direct compatible.acyclic compatible.projects target change equivalent
    have enlarged : CompatibleWith next (addDirected source a b) :=
      ⟨acyclic, compatible.symmetric, compatible.irreflexive, induced⟩
    exact ih (source := addDirected source a b) enlarged

theorem actual_diagram_extends_to_loyal_projection {old : Diagram V}
    (valid : BaseMAG old) (finite : Enumerated V) {source : Diagram V}
    (compatible : CompatibleWith old source) :
    ∃ loyal extended, LoyalEquivalent old loyal ∧ CompatibleWith loyal extended ∧
      extended.bidirected = source.bidirected := by
  obtain ⟨loyal, witness⟩ := finite_MAG_has_loyal_equivalent valid finite
  obtain ⟨start, same, sequence⟩ :=
    finite_sequence_to_subsuming_mag finite local_mark_sufficiency witness.mag valid
      (MarkovEquivalent.symm witness.equivalent) witness.loyal
  have starts : CompatibleWith start source :=
    ⟨compatible.acyclic, compatible.symmetric, compatible.irreflexive,
      transfer_projection_across_same_marks compatible.projects same.symm⟩
  obtain ⟨extended, projects, keeps⟩ := compatible_mark_sequence_preserves_spouses sequence starts
  exact ⟨loyal, extended, witness, projects, keeps⟩

#print axioms compatible_mark_sequence_preserves_spouses
#print axioms actual_diagram_extends_to_loyal_projection

end CtfLean.PAGLoyalDistrictExtension
