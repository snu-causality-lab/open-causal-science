import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.NamedTaggedWitnesses
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.TaggedCartesian

/-! The symbolic hypergraph remains the exact finest Cartesian
partition after instantiating its names in another finite alphabet. -/

namespace CtfLean.NamedTaggedCartesian

open WorldTerms Congruence FiniteExogenous
open TaggedNormalizedSupport TaggedAlphabet NamedTaggedTransport NamedTaggedWitnesses
open NormalizedHypergraph CartesianPartitions
open TaggedCartesian (ProjectedTermEvent projectTables)
open ComparisonCongruence (renameAtom)

universe u n v
variable {Var : Type u} {Name : Var → Type n} {Value : Var → Type v} {graph : Graph Var}
variable [Fintype Var] [DecidableEq Var]
variable (atoms : List (TermAtom Name graph)) (names : (x : Var) → Name x → Value x)

local notation "Selected" => chooseForcedValue atoms
local notation "Active" => normalVariables Selected
local notation "Projected" => ProjectedTermEvent (atoms.map (renameAtom names)) Active

theorem symbolic_components_cartesian (consistent : ¬ Inconsistent atoms)
    (fallback : ResponseState Value graph) :
    Cartesian Projected (components Selected) := by
  let partition := components Selected
  intro row
  constructor
  · intro accepted block _
    exact ⟨row, accepted, fun _ _ => rfl⟩
  · intro witnesses
    let tables : ResponseState Value graph :=
      fun v => if activeV : v ∈ Active then row ⟨v, activeV⟩ else fallback v
    have projected : projectTables Active tables = row := by
      funext v
      exact dite_eq_left v.property
    refine ⟨tables, ?_, projected⟩
    apply actual_event_of_local_witnesses names consistent Selected (chooseForcedValue_correct consistent) tables
    intro x args a forced
    have rootUses : UsesMechanism x (normalizeProper Selected (.mechanism x args)) := Or.inl rfl
    have rootActive : x ∈ Active :=
      (mem_normalVariables Selected x).mpr ⟨x, args, a, forced, rootUses⟩
    obtain ⟨witnessRow, ⟨witness, accepted, projection⟩, agree⟩ :=
      witnesses (partition.part x) (partition.part_mem.mpr rootActive)
    refine ⟨witness, accepted, ?_⟩
    intro v used
    have vActive := (mem_normalVariables Selected v).mpr ⟨x, args, a, forced, used⟩
    have sameBlock := shares_atom_same_part Selected (v := ⟨x, rootActive⟩) (w := ⟨v, vActive⟩)
      ⟨x, args, a, forced, rootUses, used⟩
    have inBlock : v ∈ partition.part x := sameBlock.symm ▸ partition.mem_part vActive
    let index : ↥Active := ⟨v, vActive⟩
    calc tables v = row index := congrFun projected index
      _ = witnessRow index := agree index inBlock
      _ = witness v := (congrFun projection index).symm

theorem actual_cartesian_keeps_sharing (consistent : ¬ Inconsistent atoms)
    (embed : TagEmbedding atoms Value) (preserves : PreservesNames names embed)
    {partition : Finpartition Active} (cartesian : Cartesian Projected partition)
    (v w : ↥Active) (shared : SharesAtom Selected v.val w.val) :
    partition.part v.val = partition.part w.val := by
  classical
  by_contra split
  let color (u : Var) : Bool := decide (partition.part u = partition.part v.val)
  have vColor : color v.val = true := by simp [color]
  have wColor : color w.val = false := by simp [color, Ne.symm split]
  have different : color v.val ≠ color w.val := by simp [vColor, wColor]
  obtain ⟨root, args, a, forced, vUses, wUses⟩ := shared
  let first := colorTables embed (fun _ => false)
  let second := colorTables embed (fun _ => true)
  have firstHolds : actualEvent atoms names first := uniform_tables_accepted names embed preserves false
  have secondHolds : actualEvent atoms names second := uniform_tables_accepted names embed preserves true
  let tables : ResponseState Value graph := fun u => if color u then second u else first u
  have rejected : ¬ actualEvent atoms names tables := recombination_fails names embed preserves Selected
    (chooseForcedValue_correct consistent) color args forced vUses wUses different
  have acceptedProjection : Projected (projectTables Active tables) := by
    apply (cartesian _).mpr
    intro block listed
    by_cases matching : block = partition.part v.val
    · refine ⟨projectTables Active second, ⟨second, secondHolds, rfl⟩, ?_⟩
      intro u inBlock
      have same := partition.part_eq_of_mem listed inBlock
      change (if color u.val then second u.val else first u.val) = second u.val
      simp [color, same, matching]
    · refine ⟨projectTables Active first, ⟨first, firstHolds, rfl⟩, ?_⟩
      intro u inBlock
      have same := partition.part_eq_of_mem listed inBlock
      change (if color u.val then second u.val else first u.val) = first u.val
      simp [color, same, matching]
  obtain ⟨actual, actualAccepted, sameProjection⟩ := acceptedProjection
  apply rejected
  apply (actual_event_agrees_on_normalUses names consistent Selected
    (chooseForcedValue_correct consistent) ?_).mp actualAccepted
  intro u used
  exact congrFun sameProjection ⟨u, (mem_normalVariables Selected u).mpr used⟩

theorem symbolic_components_finest (consistent : ¬ Inconsistent atoms)
    (embed : TagEmbedding atoms Value) (preserves : PreservesNames names embed) :
    Cartesian Projected (components Selected) ∧
      ∀ other, Cartesian Projected other → components Selected ≤ other :=
  ⟨symbolic_components_cartesian atoms names consistent (colorTables embed (fun _ => false)),
    fun other cartesian => refines_of_shares_atom Selected other
      (actual_cartesian_keeps_sharing atoms names consistent embed preserves cartesian)⟩

#print axioms symbolic_components_cartesian
#print axioms symbolic_components_finest

end CtfLean.NamedTaggedCartesian
