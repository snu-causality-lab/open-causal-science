import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.TermDAGEvaluation

/-! The inconsistency branch of ctf-ID requires a district of size at
least two. One mechanism uses at most one setting for each variable. -/

namespace CtfLean.SingletonDistrictConsistency

open WorldTerms TermDAGEvaluation

universe u v

variable {V : Type u} {Value : V → Type v} {graph : Graph V} {retained : V → Prop}

private theorem noSelfParent (x : V) : ¬ graph.parent x x :=
  fun edge => Nat.lt_irrefl _ (graph.parentBefore edge)

theorem singleton_symbolically_consistent (dag : TermDAG Value graph retained) (member : V) :
    SymbolicallyConsistent dag (fun x => x = member) := by
  intro x left right leftRequested rightRequested
  rcases leftRequested with ⟨hx, leftInside, leftEq⟩ |
    ⟨y, hy, leftInside, leftEdge, leftEq⟩
  · rcases rightRequested with ⟨_, _, rfl⟩ | ⟨z, _, rightInside, rightEdge, _⟩
    · exact leftEq
    · subst member
      subst z
      exact False.elim (noSelfParent x rightEdge)
  · rcases rightRequested with ⟨_, rightInside, _⟩ |
      ⟨z, _, rightInside, _, rfl⟩
    · subst member
      subst y
      exact False.elim (noSelfParent x leftEdge)
    · subst y
      subst z
      exact leftEq

#print axioms singleton_symbolically_consistent

end CtfLean.SingletonDistrictConsistency
