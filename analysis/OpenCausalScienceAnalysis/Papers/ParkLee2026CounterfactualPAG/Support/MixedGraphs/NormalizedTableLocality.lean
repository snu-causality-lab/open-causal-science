import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.TaggedNormalizedSupport
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.MixedGraphs.FiniteExogenous

/-! Each normalized equation is determined by the response tables of just
the mechanism symbols occurring in that equation. -/

namespace CtfLean.NormalizedTableLocality

open WorldTerms Congruence FiniteExogenous TaggedNormalizedSupport

universe u v
variable {Var : Type u} {Value : Var → Type v} {graph : Graph Var}
variable {atoms : List (TermAtom Value graph)}

theorem event_of_local_normalized_witnesses
    (consistent : ¬ Inconsistent atoms)
    (selected : ForcedValue Value graph) (selection : IsSelection atoms selected)
    (tables : ResponseState Value graph)
    (witness : ∀ (x : Var) (args : (p : Var) → graph.parent p x → Term Value graph p) (a : Value x),
      selected (.mechanism x args) = some a →
      ∃ source : ResponseState Value graph,
        termEventHolds (tableModel Value graph) source atoms ∧
        ∀ v, UsesMechanism v (normalizeProper selected (.mechanism x args)) → tables v = source v) :
    termEventHolds (tableModel Value graph) tables atoms := by
  apply (normalized_event_iff (tableModel Value graph) tables consistent selected selection).mpr
  intro x args a forced
  obtain ⟨source, holds, agree⟩ := witness x args a forced
  have sourceHolds := (normalized_event_iff (tableModel Value graph) source consistent selected selection).mp holds
  have same := eval_eq_of_mechanism_agreement (tableModel Value graph) (tableModel Value graph)
    tables source (normalizeProper selected (.mechanism x args)) agree
  exact same.trans (sourceHolds x args a forced)

theorem event_eq_of_agreement_on_normal_uses
    (consistent : ¬ Inconsistent atoms)
    (selected : ForcedValue Value graph) (selection : IsSelection atoms selected)
    {first second : ResponseState Value graph}
    (agree : ∀ v, NormalUses selected v → first v = second v) :
    termEventHolds (tableModel Value graph) first atoms ↔
      termEventHolds (tableModel Value graph) second atoms := by
  constructor
  · intro accepted
    exact event_of_local_normalized_witnesses consistent selected selection second (fun x args a forced =>
      ⟨first, accepted, fun v used => (agree v ⟨x, args, a, forced, used⟩).symm⟩)
  · intro accepted
    exact event_of_local_normalized_witnesses consistent selected selection first (fun x args a forced =>
      ⟨second, accepted, fun v used => agree v ⟨x, args, a, forced, used⟩⟩)

#print axioms event_of_local_normalized_witnesses
#print axioms event_eq_of_agreement_on_normal_uses

end CtfLean.NormalizedTableLocality
