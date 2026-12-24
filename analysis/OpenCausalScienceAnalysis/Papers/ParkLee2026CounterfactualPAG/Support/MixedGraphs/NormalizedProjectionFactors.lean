import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.NormalizedComponentAtoms
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.NormalizedHypergraph
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.NormalizedTableLocality

/-! Projecting a nonempty term event onto a union of normalized hypergraph
components is the conjunction of exactly the normalized atoms in that block. -/

namespace CtfLean.NormalizedProjectionFactors

open WorldTerms Congruence FiniteExogenous
open NormalizedComponentAtoms NormalizedHypergraph TaggedNormalizedSupport

universe u v
variable {Var : Type u} {Value : Var → Type v} {graph : Graph Var}
variable [Fintype Var] [DecidableEq Var]
variable (atoms : List (TermAtom Value graph))

local notation "Selected" => chooseForcedValue atoms
local notation "Active" => normalVariables Selected
local notation "Event" => termEventHolds (tableModel Value graph)

theorem mechanism_in_block_iff_root_in_block
    (partition : Finpartition Active) (refines : components Selected ≤ partition)
    {block : Finset Var} (listed : block ∈ partition.parts)
    {x v : Var} (args : (p : Var) → graph.parent p x → Term Value graph p)
    {a : Value x} (forced : Selected (.mechanism x args) = some a)
    (vUses : UsesMechanism v (normalizeProper Selected (.mechanism x args))) :
    v ∈ block ↔ x ∈ block := by
  have xUses : UsesMechanism x (normalizeProper Selected (.mechanism x args)) := Or.inl rfl
  have xActive : x ∈ Active := (mem_normalVariables Selected x).mpr ⟨x, args, a, forced, xUses⟩
  have vActive : v ∈ Active := (mem_normalVariables Selected v).mpr ⟨x, args, a, forced, vUses⟩
  let finer := components Selected
  have same := shares_atom_same_part Selected (v := ⟨x, xActive⟩) (w := ⟨v, vActive⟩)
    ⟨x, args, a, forced, xUses, vUses⟩
  obtain ⟨coarseBlock, found, includes⟩ := refines (finer.part_mem.mpr xActive)
  have xIn := includes (finer.mem_part xActive)
  have vIn : v ∈ coarseBlock := includes (same.symm ▸ finer.mem_part vActive)
  have sameCoarse := (partition.part_eq_of_mem found vIn).trans
    (partition.part_eq_of_mem found xIn).symm
  simp only [← partition.part_eq_iff_mem listed, sameCoarse]

theorem projection_iff_blockAtoms (consistent : ¬ Inconsistent atoms)
    (nonempty : ∃ accepted : ResponseState Value graph, Event accepted atoms)
    (partition : Finpartition Active) (refines : components Selected ≤ partition)
    {block : Finset Var} (listed : block ∈ partition.parts) (tables : ResponseState Value graph) :
    (∃ source : ResponseState Value graph, Event source atoms ∧ ∀ v ∈ block, tables v = source v) ↔
      Event tables (blockAtoms atoms (fun v => v ∈ block)) := by
  classical
  let model := tableModel Value graph
  let selection : IsSelection atoms Selected := chooseForcedValue_correct consistent
  constructor
  · rintro ⟨source, accepted, agrees⟩
    have normalized := (normalized_event_iff model source consistent Selected selection).mp accepted
    apply (blockAtoms_holds_iff atoms consistent (fun v => v ∈ block) model tables).mpr
    intro x args a located forced
    have agreesOn (v : Var) (used : UsesMechanism v (normalizeProper Selected (.mechanism x args))) :
        model.mechanism v tables = model.mechanism v source :=
      agrees v ((mechanism_in_block_iff_root_in_block atoms partition refines listed args forced used).mpr located)
    exact (eval_eq_of_mechanism_agreement model model tables source _ agreesOn).trans
      (normalized x args a forced)
  · intro accepted
    have localAtoms := (blockAtoms_holds_iff atoms consistent
      (fun v => v ∈ block) model tables).mp accepted
    obtain ⟨fallback, fallbackHolds⟩ := nonempty
    let combined : ResponseState Value graph := fun v => if v ∈ block then tables v else fallback v
    refine ⟨combined, ?_, fun v present => (ite_eq_left present).symm⟩
    apply (normalized_event_iff model combined consistent Selected selection).mpr
    intro x args a forced
    let term := normalizeProper Selected (.mechanism x args)
    by_cases located : x ∈ block
    · have agreesOn (v : Var) (used : UsesMechanism v term) :
          model.mechanism v combined = model.mechanism v tables :=
        ite_eq_left ((mechanism_in_block_iff_root_in_block atoms partition refines listed args forced used).mpr located)
      exact (eval_eq_of_mechanism_agreement model model combined tables term agreesOn).trans
        (localAtoms x args a located forced)
    · have agreesOn (v : Var) (used : UsesMechanism v term) :
          model.mechanism v combined = model.mechanism v fallback :=
        ite_eq_right (fun inBlock => located
          ((mechanism_in_block_iff_root_in_block atoms partition refines listed args forced used).mp inBlock))
      have normalized := (normalized_event_iff model fallback consistent Selected selection).mp fallbackHolds
      exact (eval_eq_of_mechanism_agreement model model combined fallback term agreesOn).trans
        (normalized x args a forced)

#print axioms projection_iff_blockAtoms

end CtfLean.NormalizedProjectionFactors
