import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.TaggedNormalizedSupport
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.BidirectedCartesianMerge

/-! The hypergraph includes exactly the mechanisms occurring in the
retained normalized equations and connects mechanisms in the same equation. -/

namespace CtfLean.NormalizedHypergraph

open WorldTerms Congruence TaggedNormalizedSupport BidirectedCartesianMerge

universe u v
variable {Var : Type u} {Value : Var → Type v} {graph : Graph Var}
variable (selected : ForcedValue Value graph)

/-- Two mechanisms are members of the same hyperedge when a single
retained equation uses both after normalization. -/
def SharesAtom (v w : Var) : Prop :=
  ∃ (x : Var) (args : (p : Var) → graph.parent p x → Term Value graph p) (a : Value x),
    selected (.mechanism x args) = some a ∧
    UsesMechanism v (normalizeProper selected (.mechanism x args)) ∧
    UsesMechanism w (normalizeProper selected (.mechanism x args))

variable [Fintype Var]

noncomputable def normalVariables : Finset Var :=
  open Classical in Finset.univ.filter (NormalUses selected)

@[simp]
theorem mem_normalVariables (v : Var) : v ∈ normalVariables selected ↔ NormalUses selected v := by
  classical
  simp [normalVariables]

variable [DecidableEq Var]

noncomputable def components : Finpartition (normalVariables selected) :=
  merge (⊥ : Finpartition (normalVariables selected)) (SharesAtom selected)

omit [Fintype Var] in

private theorem singleton_part {active : Finset Var} (v : ↥active) :
    (⊥ : Finpartition active).part v.val = {v.val} := by
  apply (⊥ : Finpartition active).part_eq_of_mem
  · exact Finpartition.mem_bot_iff.mpr ⟨v.val, v.property, rfl⟩
  · exact Finset.mem_singleton_self _

theorem part_eq_iff_connected {v w : ↥(normalVariables selected)} :
    (components selected).part v.val = (components selected).part w.val ↔
      Relation.EqvGen (fun a b : ↥(normalVariables selected) => SharesAtom selected a.val b.val) v w := by
  rw [components, parts_eq_iff_connected]
  constructor
  · intro linked
    induction linked with
    | rel a b step =>
      rcases step with equal | same
      · rw [singleton_part a, singleton_part b] at equal
        have equalVertex : a = b := Subtype.ext (Finset.singleton_injective equal)
        subst b
        exact .refl _
      · exact .rel _ _ same
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ left right => exact .trans _ _ _ left right
  · intro linked
    induction linked with
    | rel _ _ step => exact .rel _ _ (Or.inr step)
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ left right => exact .trans _ _ _ left right

theorem shares_atom_same_part {v w : ↥(normalVariables selected)}
    (same : SharesAtom selected v.val w.val) :
    (components selected).part v.val = (components selected).part w.val :=
  (part_eq_iff_connected selected).mpr (.rel _ _ same)

theorem refines_of_shares_atom (partition : Finpartition (normalVariables selected))
    (keeps : ∀ v w : ↥(normalVariables selected), SharesAtom selected v.val w.val →
      partition.part v.val = partition.part w.val) :
    components selected ≤ partition :=
  merge_refines ⊥ (SharesAtom selected) bot_le keeps

#print axioms part_eq_iff_connected
#print axioms refines_of_shares_atom

end CtfLean.NormalizedHypergraph
