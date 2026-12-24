import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ComparisonEquivalence
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.MixedGraphs.FiniteExogenous

/-! Above the comparison threshold, equality of actual response-table
event predicates is exactly mutual ground entailment. -/

namespace CtfLean.ComparisonResponsePredicates

open WorldTerms FiniteExogenous ComparisonCongruence ComparisonEquivalence

universe u v w
variable {Var : Type u} {Value : Var → Type v} {graph : Graph Var}
variable {Alphabet : Var → Type w}

def responsePredicate (names : (x : Var) → Value x → Alphabet x)
    (event : Event (Value := Value) (graph := graph)) (tables : ResponseState Alphabet graph) : Prop :=
  termEventHolds (tableModel Alphabet graph) tables (event.map (renameAtom names))

variable [Fintype Var] [∀ x, Fintype (Value x)] [∀ x, Fintype (Alphabet x)]

theorem equivalent_iff_equal_response_predicates (pair : Pair (Value := Value) (graph := graph))
    (names : (x : Var) → Value x → Alphabet x) (injective : InjectiveOnNames pair.1 pair.2 names)
    (room : ∀ x, pairThreshold pair x ≤ Fintype.card (Alphabet x)) :
    EquivalentByClosure pair.1 pair.2 ↔
      responsePredicate names pair.1 = responsePredicate names pair.2 := by
  have test := equivalent_iff_on_every_sufficient_alphabet pair names injective room
  constructor
  · intro same
    funext tables
    apply propext
    let interpretation : Model Alphabet Unit graph := ⟨fun x _ => tables x⟩
    have semantic := test.mp same interpretation
    exact (term_event_compression interpretation () _).trans
      (semantic.trans (term_event_compression interpretation () _).symm)
  · intro predicates
    apply test.mpr
    intro interpretation
    have semantic := Iff.of_eq (congrFun predicates (responseState interpretation ()))
    exact (term_event_compression interpretation () _).symm.trans
      (semantic.trans (term_event_compression interpretation () _))

theorem distinct_response_predicates_above_collectionThreshold
    (pairs : List (Pair (Value := Value) (graph := graph)))
    (room : ∀ x, collectionThreshold pairs x ≤ Fintype.card (Alphabet x))
    {pair : Pair (Value := Value) (graph := graph)} (member : pair ∈ pairs)
    (names : (x : Var) → Value x → Alphabet x) (injective : InjectiveOnNames pair.1 pair.2 names)
    (different : ¬ EquivalentByClosure pair.1 pair.2) :
    ∃ tables : ResponseState Alphabet graph,
      ¬ (responsePredicate names pair.1 tables ↔ responsePredicate names pair.2 tables) := by
  obtain ⟨interpretation, separates⟩ :=
    distinct_pairs_above_collectionThreshold pairs room member names injective different
  refine ⟨responseState interpretation (), ?_⟩
  intro equal
  exact separates ((term_event_compression interpretation () _).symm.trans
    (equal.trans (term_event_compression interpretation () _)))

#print axioms equivalent_iff_equal_response_predicates
#print axioms distinct_response_predicates_above_collectionThreshold

end CtfLean.ComparisonResponsePredicates
