import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.SymbolicCrossCancellation

/-! Transfer a surviving symbolic class into the corresponding actual
predicate multiset above the cross-comparison bound. -/

namespace CtfLean.SymbolicFactorCancellation

open WorldTerms FiniteExogenous ComparisonEquivalence ComparisonResponsePredicates

variable {V : Type} [Fintype V] {Name Alphabet : V → Type} {graph : Graph V}
variable [∀ x, Fintype (Name x)] [∀ x, Fintype (Alphabet x)]

local notation "Atoms" => List (TermAtom Name graph)
local notation "Predicate" => ResponseState Alphabet graph → Prop

noncomputable section
open Classical

theorem interpreted_residual_membership
    (left right : List Atoms) (names : ∀ x, Name x → Alphabet x)
    (preserves : PreservesNames (left ++ right) names)
    (room : ∀ x, collectionThreshold (crossPairs left right) x ≤ Fintype.card (Alphabet x))
    (symbol : Label (left ++ right)) :
    let meaning := interpret (left ++ right) names preserves symbol
    let a : Multiset Predicate := left.map (responsePredicate names)
    let b : Multiset Predicate := right.map (responsePredicate names)
    (symbol ∈ leftLabels left right - rightLabels left right → meaning ∈ a - b) ∧
    (symbol ∈ rightLabels left right - leftLabels left right → meaning ∈ b - a) := by
  dsimp only
  have comparison := interpret_cross_cancellation_above_threshold left right names preserves room
  exact ⟨fun member => comparison.1 ▸ Multiset.mem_map.mpr ⟨symbol, member, rfl⟩,
    fun member => comparison.2.1 ▸ Multiset.mem_map.mpr ⟨symbol, member, rfl⟩⟩

#print axioms interpreted_residual_membership

end
end CtfLean.SymbolicFactorCancellation
