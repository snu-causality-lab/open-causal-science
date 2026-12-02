module
public import OpenCausalScience.Graph.MSeparation

/-! Claassen and Bucur (UAI 2022), Definition 2, Figure 1 and Table 1.
https://proceedings.mlr.press/v180/claassen22a.html -/

namespace OpenCausalScience.Papers.ClaassenBucur2022.OrderedTriples

open MarkedGraph

@[expose] public section

variable {n : Nat}

def isTriple (g : MarkedGraph n) (a b c : Fin n) : Bool :=
  a != c && g.adjacent a b && g.adjacent b c

def extendsAt (g : MarkedGraph n) (prior : Fin n → Fin n → Fin n → Bool)
    (a b c : Fin n) : Bool :=
  (List.finRange n).any fun q =>
    prior q a b && g.collider q a b && prior q a c && !(g.collider q a c)

/-- The union of the collider and noncollider triples of order at most k
in Definition 2. Either endpoint can serve as the first vertex. -/
def orderedWithin (g : MarkedGraph n) : Nat → Fin n → Fin n → Fin n → Bool
  | 0, a, b, c => isTriple g a b c && !(g.adjacent a c)
  | k + 1, a, b, c => orderedWithin g k a b c ||
      (isTriple g a b c && (extendsAt g (orderedWithin g k) a b c ||
        extendsAt g (orderedWithin g k) c b a))

/-- A result from an earlier round remains in every later cumulative round. -/
theorem ordered_mono (g : MarkedGraph n) (a b c : Fin n) {k l : Nat}
    (order : orderedWithin g k a b c = true) (le : k ≤ l) :
    orderedWithin g l a b c = true := by
  induction le with
  | refl => exact order
  | step _ ih => simp [orderedWithin, ih]

/-- The positive-round recurrence has exactly the two endpoint choices
for applying Definition 2's collider/noncollider condition. -/
theorem ordered_succ_iff (g : MarkedGraph n) (k : Nat) (a b c : Fin n) :
    orderedWithin g (k + 1) a b c = true ↔ orderedWithin g k a b c = true ∨
      (isTriple g a b c = true ∧
        ((∃ q, orderedWithin g k q a b = true ∧ g.collider q a b = true ∧
          orderedWithin g k q a c = true ∧ g.collider q a c = false) ∨
         (∃ q, orderedWithin g k q c b = true ∧ g.collider q c b = true ∧
          orderedWithin g k q c a = true ∧ g.collider q c a = false))) := by
  simp only [orderedWithin, extendsAt, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true,
    List.mem_finRange, true_and, Bool.not_eq_true', and_assoc]

namespace Figure1

/-- A, B, C, D, E in that order. -/
def graph : MarkedGraph 5 := ofAscending fun left right =>
  match left.val, right.val with
  | 0, 1 | 1, 4 | 2, 4 => some (false, true)
  | 1, 2 | 2, 3 | 3, 4 => some (true, true)
  | _, _ => none

abbrev Triple := Fin 5 × Fin 5 × Fin 5

/-- Keep one representative of each triple under endpoint reversal. -/
def triples : List Triple :=
  (List.finRange 5).flatMap fun a => (List.finRange 5).flatMap fun b =>
    ((List.finRange 5).filter (a < ·)).map fun c => (a, b, c)

def atOrder (k : Nat) (collider : Bool) : List Triple :=
  triples.filter fun (a, b, c) =>
    orderedWithin graph k a b c && (k == 0 || !(orderedWithin graph (k - 1) a b c)) &&
      graph.collider a b c == collider

set_option maxRecDepth 4096 in
theorem table_one :
    atOrder 0 true = [(0, 1, 2), (1, 2, 3), (1, 4, 3)] ∧
    atOrder 0 false = [(0, 1, 4)] ∧
    atOrder 1 true = [] ∧ atOrder 1 false = [(1, 2, 4)] ∧
    atOrder 2 true = [(2, 3, 4)] ∧ atOrder 2 false = [] ∧
    atOrder 3 true = [] ∧ atOrder 3 false = [] := by decide +kernel

end Figure1
end
end OpenCausalScience.Papers.ClaassenBucur2022.OrderedTriples
