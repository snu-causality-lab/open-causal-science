import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ComparisonAlphabet

/-! Mutual ground entailment agrees with equality of event predicates on
any common finite alphabet above a size bound for the pair. -/

namespace CtfLean.ComparisonEquivalence

open WorldTerms Congruence ComparisonCongruence ComparisonAlphabet

universe u v w
variable {Var : Type u} {Value : Var → Type v} {graph : Graph Var}
variable {Alphabet : Var → Type w}

abbrev Event := List (TermAtom Value graph)
abbrev Pair := Event (Value := Value) (graph := graph) × Event (Value := Value) (graph := graph)

def EquivalentByClosure (first second : Event (Value := Value) (graph := graph)) : Prop :=
  ClosureEntails first second ∧ ClosureEntails second first

theorem present_swap {first second : Event (Value := Value) (graph := graph)}
    {x : Var} {term : Term Value graph x} (present : Present first second term) :
    Present second first term := by
  obtain ⟨atom, member, occurrence⟩ := present
  exact ⟨atom, List.mem_append.mpr ((List.mem_append.mp member).symm), occurrence⟩

theorem names_injective_swap {first second : Event (Value := Value) (graph := graph)}
    {names : (x : Var) → Value x → Alphabet x} (injective : InjectiveOnNames first second names) :
    InjectiveOnNames second first names :=
  fun x a b aPresent bPresent => injective x a b (present_swap aPresent) (present_swap bPresent)

variable [Fintype Var]

noncomputable def pairThreshold (pair : Pair (Value := Value) (graph := graph)) (x : Var) : ℕ :=
  max (requiredAlphabetSize pair.1 pair.2 x) (requiredAlphabetSize pair.2 pair.1 x)

noncomputable def collectionThreshold (pairs : List (Pair (Value := Value) (graph := graph))) (x : Var) : ℕ :=
  pairs.foldr (fun pair remaining => max (pairThreshold pair x) remaining) 1

theorem pairThreshold_le_collectionThreshold
    {pairs : List (Pair (Value := Value) (graph := graph))} {pair : Pair (Value := Value) (graph := graph)}
    (member : pair ∈ pairs) (x : Var) :
    pairThreshold pair x ≤ collectionThreshold pairs x := by
  induction pairs with
  | nil => exact (List.not_mem_nil member).elim
  | cons first rest ih =>
    change pairThreshold pair x ≤ max (pairThreshold first x) (collectionThreshold rest x)
    rcases List.mem_cons.mp member with rfl | remaining
    · exact le_max_left _ _
    · exact (ih remaining).trans (le_max_right _ _)

variable [∀ x, Fintype (Value x)] [∀ x, Fintype (Alphabet x)]

theorem equivalent_iff_on_every_sufficient_alphabet (pair : Pair (Value := Value) (graph := graph))
    (names : (x : Var) → Value x → Alphabet x) (injective : InjectiveOnNames pair.1 pair.2 names)
    (room : ∀ x, pairThreshold pair x ≤ Fintype.card (Alphabet x)) :
    EquivalentByClosure pair.1 pair.2 ↔
      ∀ interpretation : Model Alphabet Unit graph,
        termEventHolds interpretation () (pair.1.map (renameAtom names)) ↔
          termEventHolds interpretation () (pair.2.map (renameAtom names)) := by
  have forward := closureEntails_iff_semantics_above_bound pair.1 pair.2 names injective
    (fun x => (le_max_left _ _).trans (room x))
  have backward := closureEntails_iff_semantics_above_bound pair.2 pair.1 names
    (names_injective_swap injective) (fun x => (le_max_right _ _).trans (room x))
  exact ⟨fun test interpretation => ⟨forward.mp test.1 interpretation, backward.mp test.2 interpretation⟩,
    fun semantics => ⟨forward.mpr (fun interpretation => (semantics interpretation).mp),
      backward.mpr (fun interpretation => (semantics interpretation).mpr)⟩⟩

theorem distinct_predicates_on_every_sufficient_alphabet (pair : Pair (Value := Value) (graph := graph))
    (names : (x : Var) → Value x → Alphabet x) (injective : InjectiveOnNames pair.1 pair.2 names)
    (room : ∀ x, pairThreshold pair x ≤ Fintype.card (Alphabet x))
    (different : ¬ EquivalentByClosure pair.1 pair.2) :
    ∃ interpretation : Model Alphabet Unit graph,
      ¬ (termEventHolds interpretation () (pair.1.map (renameAtom names)) ↔
        termEventHolds interpretation () (pair.2.map (renameAtom names))) := by
  classical
  by_cases entails : ClosureEntails pair.1 pair.2
  · have failure : ¬ ClosureEntails pair.2 pair.1 := fun backward => different ⟨entails, backward⟩
    obtain ⟨model, accepts, rejects⟩ := separator_on_every_larger_alphabet pair.2 pair.1 names
      (names_injective_swap injective) (fun x => (le_max_right _ _).trans (room x)) failure
    exact ⟨model, fun agrees => rejects (agrees.mpr accepts)⟩
  · obtain ⟨model, accepts, rejects⟩ := separator_on_every_larger_alphabet pair.1 pair.2 names
      injective (fun x => (le_max_left _ _).trans (room x)) entails
    exact ⟨model, fun agrees => rejects (agrees.mp accepts)⟩

/-- One componentwise maximum accommodates any finite list of comparison
pairs, including all cross-pairs of normalized factors. -/
theorem distinct_pairs_above_collectionThreshold (pairs : List (Pair (Value := Value) (graph := graph)))
    (room : ∀ x, collectionThreshold pairs x ≤ Fintype.card (Alphabet x))
    {pair : Pair (Value := Value) (graph := graph)} (member : pair ∈ pairs)
    (names : (x : Var) → Value x → Alphabet x) (injective : InjectiveOnNames pair.1 pair.2 names)
    (different : ¬ EquivalentByClosure pair.1 pair.2) :
    ∃ interpretation : Model Alphabet Unit graph,
      ¬ (termEventHolds interpretation () (pair.1.map (renameAtom names)) ↔
        termEventHolds interpretation () (pair.2.map (renameAtom names))) :=
  distinct_predicates_on_every_sufficient_alphabet pair names injective
    (fun x => (pairThreshold_le_collectionThreshold member x).trans (room x)) different

#print axioms equivalent_iff_on_every_sufficient_alphabet
#print axioms distinct_pairs_above_collectionThreshold

end CtfLean.ComparisonEquivalence
