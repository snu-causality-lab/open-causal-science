import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ExecutableTermTable

/-! Detect two distinct mechanism applications of a single variable in
the shared subterm table. Named values do not count as mechanism nodes. -/

namespace CtfLean.ExecutableCongruence

open WorldTerms Congruence

universe u v

variable {V : Type u} {Value : V → Type v} {graph : Graph V}

private def mechanismSort : TermKey Value graph → Option V
  | ⟨_, .constant _ _⟩ => none
  | ⟨x, .mechanism _ _⟩ => some x

private theorem mechanismSort_iff {key : TermKey Value graph} {x : V} :
    mechanismSort key = some x ↔
      ∃ args : (p : V) → graph.parent p x → Term Value graph p, key = ⟨x, .mechanism x args⟩ := by
  rcases key with ⟨y, term⟩
  cases term with
  | constant y a =>
    constructor
    · simp [mechanismSort]
    · rintro ⟨_, impossible⟩
      cases impossible
  | mechanism y args =>
    constructor
    · intro found
      have equal : y = x := Option.some.inj found
      subst x
      exact ⟨args, rfl⟩
    · rintro ⟨_, equal⟩
      cases equal
      rfl

variable [DecidableEq V] [∀ x, DecidableEq (Value x)]
variable (parents : Parents graph)
variable (complete : ∀ (x p : V) (edge : graph.parent p x), ⟨p, edge⟩ ∈ parents x)
variable (atoms : List (TermAtom Value graph))

private def copiesAt {n : Nat} (sorts : Fin n → Option V) (first second : Fin n) : Bool :=
  match sorts first, sorts second with
  | some left, some right => decide (left = right) && decide (first ≠ second)
  | _, _ => false

private theorem copiesAt_iff {n : Nat} {sorts : Fin n → Option V} {first second : Fin n} :
    copiesAt sorts first second = true ↔
      first ≠ second ∧ ∃ x, sorts first = some x ∧ sorts second = some x := by
  cases h1 : sorts first <;> cases h2 : sorts second <;>
    simp [copiesAt, h1, h2]
  constructor
  · rintro ⟨equal, different⟩
    exact ⟨different, equal.symm⟩
  · rintro ⟨different, equal⟩
    exact ⟨equal.symm, different⟩

/-- Both indices come from the deduplicated shared term table. -/
def hasMechanismCopies : Bool :=
  let table := ofAtoms parents complete atoms
  let sorts := mechanismSort ∘ table.key
  (List.finRange _).any fun first =>
    (List.finRange _).any fun second => copiesAt sorts first second

theorem hasMechanismCopies_iff :
    hasMechanismCopies parents complete atoms = true ↔
      ∃ (x : V) (left right : (p : V) → graph.parent p x → Term Value graph p),
        left ≠ right ∧ Appears atoms (.mechanism x left) ∧ Appears atoms (.mechanism x right) := by
  let table := ofAtoms parents complete atoms
  change (List.finRange _).any (fun i =>
    (List.finRange _).any (fun j => copiesAt (mechanismSort ∘ table.key) i j)) = true ↔ _
  simp only [List.any_eq_true, List.mem_finRange, true_and, copiesAt_iff,
    Function.comp_apply, mechanismSort_iff]
  constructor
  · rintro ⟨i, j, different, x, ⟨left, leftKey⟩, ⟨right, rightKey⟩⟩
    refine ⟨x, left, right, ?_, (table.covers _).mpr ⟨i, leftKey⟩,
      (table.covers _).mpr ⟨j, rightKey⟩⟩
    intro equal
    subst right
    exact different (table.keyInjective (leftKey.trans rightKey.symm))
  · rintro ⟨x, left, right, different, leftOccurs, rightOccurs⟩
    obtain ⟨i, leftKey⟩ := (table.covers _).mp leftOccurs
    obtain ⟨j, rightKey⟩ := (table.covers _).mp rightOccurs
    refine ⟨i, j, ?_, x, ⟨left, leftKey⟩, ⟨right, rightKey⟩⟩
    intro equal
    subst j
    have sameKey := leftKey.symm.trans rightKey
    cases sameKey
    exact different rfl

#print axioms hasMechanismCopies_iff

end CtfLean.ExecutableCongruence
