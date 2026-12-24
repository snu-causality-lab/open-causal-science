import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.FiniteEventSums
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.FiniteLists

/-! Weight a finite image by its point masses. This connects response-table
compression to the ordinary-kernel representation without restricting the
original exogenous carrier to a finite type. -/

namespace CtfLean.WeightedCompression

open WorldTerms KernelSemantics KernelFactorization FiniteExogenous FiniteEventSums

universe u v w
variable {State : Type w} {Weight : Type}
variable [Add Weight] [Zero Weight] [One Weight] [LE Weight]

private theorem atom_rows_mass (law : FinitelyAdditiveProbability State Weight) (entries : List State)
    (event : State → Prop) [DecidablePred event] :
    rowMass event (entries.map fun value => (value, law.mass (fun state => state = value))) =
      (entries.map fun value => if event value then law.mass (fun state => state = value) else 0).sum := by
  induction entries with
  | nil => rfl
  | cons value tail ih =>
    simp only [List.map_cons, List.sum_cons, rowMass, ih]

private theorem mass_eq_sum_atoms (law : FinitelyAdditiveProbability State Weight)
    (entries : List State) (distinct : entries.Nodup) (all : ∀ value, value ∈ entries)
    (event : State → Prop) [DecidablePred event] :
    law.mass event =
      (entries.map fun value => if event value then law.mass (fun state => state = value) else 0).sum := by
  let piece (value : State) (state : State) := event state ∧ state = value
  have covered (state : State) : event state ↔ ∃ i ∈ entries, piece i state := by
    exact ⟨fun h => ⟨state, all state, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
  have unique (state : State) (x y : State) (_ : x ∈ entries) (_ : y ∈ entries)
      (hx : piece x state) (hy : piece y state) : x = y := hx.2.symm.trans hy.2
  rw [probability_eq_sum_of_disjoint law entries event piece distinct covered unique]
  apply congrArg List.sum
  apply List.map_congr_left
  intro value _
  by_cases has : event value
  · rw [ite_eq_left has]
    apply congrArg law.mass
    funext state
    exact propext ⟨And.right, fun eq => ⟨eq.symm ▸ has, eq⟩⟩
  · rw [ite_eq_right has, ← law.empty]
    apply congrArg law.mass
    funext state
    exact propext ⟨fun ⟨h, eq⟩ => has (eq ▸ h), False.elim⟩

/-- Finite weighted list with the same law on all subsets of the carrier. -/
noncomputable def ofProbability (law : FinitelyAdditiveProbability State Weight)
    (entries : List State) (distinct : entries.Nodup) (all : ∀ value, value ∈ entries) :
    FiniteLaw State Weight where
  rows := entries.map (fun value => (value, law.mass (fun state => state = value)))
  nonnegative := by
    intro entry listed
    obtain ⟨value, _, rfl⟩ := List.mem_map.mp listed
    exact law.nonnegative (fun state => state = value)
  normalized := by
    rw [atom_rows_mass, ← mass_eq_sum_atoms law entries distinct all, law.total]

theorem ofProbability_mass (law : FinitelyAdditiveProbability State Weight)
    (entries : List State) (distinct : entries.Nodup) (all : ∀ value, value ∈ entries) :
    mass (ofProbability law entries distinct all) = law.mass := by
  classical
  funext event
  unfold mass eventMass
  rw [show (ofProbability law entries distinct all).rows =
    entries.map (fun value => (value, law.mass (fun state => state = value))) from rfl]
  rw [atom_rows_mass, ← mass_eq_sum_atoms law entries distinct all]

variable {Var : Type u} {Value : Var → Type v} {graph : Graph Var}

/-- The response-table carrier yields a weighted finite representation
with the same full table law and the same nonadjacent-block independence. -/
theorem exists_weighted_table_law [Mul Weight] (localModel : LocalModel Value State graph)
    (law : FinitelyAdditiveProbability State Weight)
    (variables : Enumerated Var) (domains : ∀ x, Enumerated (Value x)) (default : Valuation Value)
    (bidirected : Var → Var → Prop)
    (compatible : ∀ left right, Nonadjacent bidirected left right →
      Independent law.mass (localModel.stateBlock left) (localModel.stateBlock right)) :
    ∃ weighted : FiniteLaw (ResponseState Value graph) Weight,
      mass weighted = pushforward law.mass (responseState localModel.toModel) ∧
      ∀ left right, Nonadjacent bidirected left right →
        Independent (mass weighted) (restrictBlock left) (restrictBlock right) := by
  obtain ⟨values, allValues⟩ := response_state_finite (graph := graph) variables domains default
  obtain ⟨entries, distinct, members⟩ := FiniteLists.nodup_with_same_members values
  let compressed := law.map (responseState localModel.toModel)
  let complete := fun value => (members value).mpr (allValues value)
  let weighted := ofProbability compressed entries distinct complete
  have masses := ofProbability_mass compressed entries distinct complete
  refine ⟨weighted, masses, ?_⟩
  rw [show mass weighted = compressed.mass from masses]
  exact compressed_block_compatibility localModel law.mass bidirected compatible

#print axioms ofProbability_mass
#print axioms exists_weighted_table_law

end CtfLean.WeightedCompression
