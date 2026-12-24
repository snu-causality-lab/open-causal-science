import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.NormalizedHypergraph
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.NormalizedTableLocality
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.TaggedTableRecombination

/-! The connected components of the normalized atom hypergraph give
the finest Cartesian partition when the alphabets admit the tagged models. -/

namespace CtfLean.TaggedCartesian

open WorldTerms Congruence FiniteExogenous TaggedTermModels
open TaggedNormalizedSupport TaggedAlphabet TaggedTableRecombination
open NormalizedTableLocality NormalizedHypergraph CartesianPartitions

universe u v
variable {Var : Type u} {Value : Var → Type v} {graph : Graph Var}
variable [Fintype Var] [DecidableEq Var]
variable (atoms : List (TermAtom Value graph))

def projectTables (active : Finset Var) (tables : ResponseState Value graph) :
    Row active (ResponseTable Value graph) :=
  fun v => tables v.val

def ProjectedTermEvent (active : Finset Var) (row : Row active (ResponseTable Value graph)) : Prop :=
  ∃ full : ResponseState Value graph,
    termEventHolds (tableModel Value graph) full atoms ∧ projectTables active full = row

local notation "Selected" => chooseForcedValue atoms
local notation "Active" => normalVariables Selected

/-- All normalized atoms use mechanisms from a single hypergraph component,
so compatible component projections always assemble an accepted event tuple. -/
theorem components_cartesian (consistent : ¬ Inconsistent atoms)
    (fallback : ResponseState Value graph) :
    Cartesian (ProjectedTermEvent atoms Active) (components Selected) := by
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
    apply event_of_local_normalized_witnesses consistent Selected (chooseForcedValue_correct consistent) tables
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

variable [∀ x, Fintype (Value x)]

/-- Any Cartesian partition must keep the mechanisms of each normalized
atom together, by the original-query two-color witness. -/
theorem cartesian_keeps_sharing (consistent : ¬ Inconsistent atoms)
    (room : ∀ x, namedValueCount atoms x + 2 * unnamedClassCount atoms x + 1 ≤ Fintype.card (Value x))
    {partition : Finpartition Active} (cartesian : Cartesian (ProjectedTermEvent atoms Active) partition)
    (v w : ↥Active) (shared : SharesAtom Selected v.val w.val) :
    partition.part v.val = partition.part w.val := by
  classical
  by_contra split
  let color (u : Var) : Bool := decide (partition.part u = partition.part v.val)
  have vColor : color v.val = true := by simp [color]
  have wColor : color w.val = false := by simp [color, Ne.symm split]
  have different : color v.val ≠ color w.val := by simp [vColor, wColor]
  obtain ⟨root, args, a, forced, vUses, wUses⟩ := shared
  obtain ⟨first, second, firstHolds, secondHolds, rejected⟩ :=
    recombination_falsifies_at_bound consistent room color args forced vUses wUses different
  let tables : ResponseState Value graph := fun u => if color u then second u else first u
  have acceptedProjection : ProjectedTermEvent atoms Active (projectTables Active tables) := by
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
  apply (event_eq_of_agreement_on_normal_uses consistent Selected
    (chooseForcedValue_correct consistent) ?_).mp actualAccepted
  intro u used
  exact congrFun sameProjection ⟨u, (mem_normalVariables Selected u).mpr used⟩

theorem components_finest (consistent : ¬ Inconsistent atoms)
    (room : ∀ x, namedValueCount atoms x + 2 * unnamedClassCount atoms x + 1 ≤ Fintype.card (Value x)) :
    Cartesian (ProjectedTermEvent atoms Active) (components Selected) ∧
      ∀ other, Cartesian (ProjectedTermEvent atoms Active) other → components Selected ≤ other := by
  obtain ⟨embedding, _⟩ := exists_actualAlphabetEmbeddings atoms consistent room
  exact ⟨components_cartesian atoms consistent (colorTables embedding (fun _ => false)),
    fun other cartesian => refines_of_shares_atom Selected other
      (cartesian_keeps_sharing atoms consistent room cartesian)⟩

theorem components_unique_finest (consistent : ¬ Inconsistent atoms)
    (room : ∀ x, namedValueCount atoms x + 2 * unnamedClassCount atoms x + 1 ≤ Fintype.card (Value x)) :
    ∃! finest : Finpartition Active,
      Cartesian (ProjectedTermEvent atoms Active) finest ∧
        ∀ other, Cartesian (ProjectedTermEvent atoms Active) other → finest ≤ other := by
  have own := components_finest atoms consistent room
  exact ⟨components Selected, own, fun finest other =>
    le_antisymm (other.2 _ own.1) (own.2 _ other.1)⟩

#print axioms components_cartesian
#print axioms cartesian_keeps_sharing
#print axioms components_finest
#print axioms components_unique_finest

end CtfLean.TaggedCartesian
