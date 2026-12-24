import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.TaggedCartesian
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.TaggedTableRelevance
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.EventFactorCoarsening

/-! Identify the syntactic hypergraph's vertices and finest components
with the response event input of the polynomial factorization theorem. -/

namespace CtfLean.TaggedEventFactorBridge

open WorldTerms Congruence FiniteExogenous
open TaggedAlphabet TaggedTableRelevance TaggedCartesian NormalizedHypergraph
open ResponseEventRelevance CartesianPartitions

variable {V : Type} [Fintype V] [DecidableEq V]
variable {Value : V → Type} {graph : Graph V} [∀ x, Fintype (Value x)]
variable (atoms : List (TermAtom Value graph))

abbrev termEvent (tables : ResponseState Value graph) : Prop :=
  termEventHolds (tableModel Value graph) tables atoms

omit [DecidableEq V] in
theorem normalVariables_eq_relevantVertices (consistent : ¬ Inconsistent atoms)
    (room : ∀ x, namedValueCount atoms x + 2 * unnamedClassCount atoms x + 1 ≤ Fintype.card (Value x)) :
    normalVariables (chooseForcedValue atoms) = relevantVertices (termEvent atoms) := by
  ext v
  rw [mem_normalVariables, mem_relevantVertices]
  exact occurrence_iff_table_relevant consistent room v

noncomputable def relevantComponents (consistent : ¬ Inconsistent atoms)
    (room : ∀ x, namedValueCount atoms x + 2 * unnamedClassCount atoms x + 1 ≤ Fintype.card (Value x)) :
    Finpartition (relevantVertices (termEvent atoms)) :=
  (components (chooseForcedValue atoms)).copy (normalVariables_eq_relevantVertices atoms consistent room)

omit [Fintype V] [∀ x, Fintype (Value x)] in

private theorem finest_copy {active target : Finset V} (same : active = target)
    (finest : Finpartition active)
    (cartesian : Cartesian (EventFactorCoarsening.projectedEvent (termEvent atoms) active) finest)
    (minimal : ∀ other, Cartesian (EventFactorCoarsening.projectedEvent (termEvent atoms) active)
      other → finest ≤ other) :
    Cartesian (EventFactorCoarsening.projectedEvent (termEvent atoms) target) (finest.copy same) ∧
      ∀ other, Cartesian (EventFactorCoarsening.projectedEvent (termEvent atoms) target) other →
        finest.copy same ≤ other := by
  subst target
  exact ⟨cartesian, minimal⟩

theorem relevantComponents_are_finest (consistent : ¬ Inconsistent atoms)
    (room : ∀ x, namedValueCount atoms x + 2 * unnamedClassCount atoms x + 1 ≤ Fintype.card (Value x)) :
    Cartesian (EventFactorCoarsening.projectedEvent (termEvent atoms) (relevantVertices (termEvent atoms)))
      (relevantComponents atoms consistent room) ∧
      ∀ other, Cartesian (EventFactorCoarsening.projectedEvent (termEvent atoms)
          (relevantVertices (termEvent atoms))) other →
        relevantComponents atoms consistent room ≤ other := by
  obtain ⟨cartesian, minimal⟩ := components_finest atoms consistent room
  exact finest_copy atoms (normalVariables_eq_relevantVertices atoms consistent room)
    (components (chooseForcedValue atoms)) cartesian minimal

#print axioms normalVariables_eq_relevantVertices
#print axioms relevantComponents_are_finest

end CtfLean.TaggedEventFactorBridge
