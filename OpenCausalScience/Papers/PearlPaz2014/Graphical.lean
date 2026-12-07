module
public import OpenCausalScience.Papers.PearlPaz2014.Adjustment
public import OpenCausalScience.Papers.VermaPearl1990.ExecutableQuery

/-! # The graphical conditions of Pearl and Paz (2014)

Pearl and Paz, "Confounding equivalence in causal inference",
J. Causal Inference 2(1):75–93 (2014), <https://doi.org/10.1515/jci-2013-0020>,
checked against UCLA Technical Report R-343w (October 2013).

* Definition 6 (p. 4) with Equation (6): the back-door criterion, tested as
  `(X ⊥ Y | S)` in the graph without the arrows out of `X` (`BackDoor`).
* Definition 7 (p. 7): Markov blankets of a set relative to `X`
  (`IsBlanket`), and the removal procedure of Section 4 (p. 9)
  (`markovBoundary`).
* Theorem 2 (p. 7): condition 1, `(X ⊥ (Z ∪ T) | S_I)_G`, and condition 2,
  both sets satisfy the back-door criterion (`cEquivalenceTest`).
* `c_equivalent_of_separated`: condition 1 gives `Z ∼ T` in every
  distribution with the global Markov property for `G` and the needed
  positivity.

Sets of vertices are lists. A separation statement `(a ⊥ B | C)_G` asks that
`a` be d-separated from every member of `B` outside `C`; d-separation is the
shared simple active-path relation, decided by `DAG.dSeparated`.

`Markov` is an explicit hypothesis: a d-separation of a vertex from a list
gives the independence of its coordinate from the listed coordinates. The
global Markov property (Lauritzen et al. 1990) gives it for every distribution
that factorizes along `G`; that implication is not proved in this repository.
The sufficiency of condition 2 rests on Lemma 1 (back-door adjustment), and
the necessity part of Theorem 2 rests on a parametrization argument; neither
is formalized here.
-/

namespace OpenCausalScience.Papers.PearlPaz2014.Graphical

open OpenCausalScience
open OpenCausalScience.Probability
open FiniteLaw
open OpenCausalScience.Papers.KimEtAl2026.BayesBallCorrectness
open OpenCausalScience.Papers.JungEtAl2024.StageGraph (DSeparatedBy mem_conditioningAncestors)
open OpenCausalScience.Papers.VermaPearl1990.ExecutableQuery
  (activated_of_mem_conditioningAncestors dSeparated_true_iff_dSeparatedBy)
open OpenCausalScience.Papers.PearlPaz2014.Adjustment

@[expose] public section

variable {n : Nat}

/-! ## Separation of a vertex from a list -/

/-- `(a ⊥ B | C)_G`: `a` is d-separated by `C` from each member of `B` outside `C`. -/
def SeparatedFromList (G : DAG n) (a : Fin n) (B C : List (Fin n)) : Prop :=
  ∀ b ∈ B, b ∉ C → DSeparatedBy (Conditioning.ofPredicate G C.contains) a b

def separatedFromList (G : DAG n) (a : Fin n) (B C : List (Fin n)) : Bool :=
  B.all fun b => C.contains b || G.dSeparated a b C == some true

theorem separatedFromList_iff (G : DAG n) (a : Fin n) (B C : List (Fin n)) :
    separatedFromList G a B C = true ↔ SeparatedFromList G a B C := by
  simp only [separatedFromList, SeparatedFromList, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    dSeparated_true_iff_dSeparatedBy, List.contains_iff_mem]
  constructor
  · intro h b member outside
    exact (h b member).resolve_left outside
  · intro h b member
    by_cases inside : b ∈ C
    · exact .inl inside
    · exact .inr (h b member inside)

/-! ## The back-door criterion (Definition 6) -/

/-- Membership in the descendants of `x`, `x` included. -/
def isDescendant (G : DAG n) (x v : Fin n) : Bool :=
  (G.conditioningAncestors [v]).contains x

theorem isDescendant_iff (G : DAG n) (x v : Fin n) :
    isDescendant G x v = true ↔ x = v ∨ G.DirectedWalk x v := by
  let C := Conditioning.ofPredicate G [v].contains
  have activated : C.activated x = true ↔ x = v ∨ G.DirectedWalk x v := by
    change ([v].contains x || C.descendantHit x) = true ↔ _
    rw [Bool.or_eq_true_iff, C.descendant_spec]
    constructor
    · rintro (here | ⟨w, member, walk⟩)
      · exact .inl (List.mem_singleton.mp (List.contains_iff_mem.mp here))
      · have same : w = v := List.mem_singleton.mp (List.contains_iff_mem.mp member)
        exact .inr (same ▸ walk)
    · rintro (same | walk)
      · exact .inl (List.contains_iff_mem.mpr (List.mem_singleton.mpr same))
      · exact .inr ⟨v, List.contains_iff_mem.mpr (List.mem_singleton.mpr rfl), walk⟩
  rw [← activated, isDescendant, List.contains_iff_mem]
  constructor
  · exact activated_of_mem_conditioningAncestors G [v]
  · exact mem_conditioningAncestors C (fun _ h => List.contains_iff_mem.mp h)

/-- `G` without the arrows out of `x`. -/
def removeOutgoing (G : DAG n) (x : Fin n) : DAG n where
  edge u v := G.edge u v && !(u == x)
  rank := G.rank
  edge_increases u v h := G.edge_increases u v (Bool.and_eq_true_iff.mp h).1

/-- Definition 6 with condition 2′ (Equation (6)). -/
def BackDoor (G : DAG n) (x y : Fin n) (S : List (Fin n)) : Prop :=
  (∀ s ∈ S, ¬ (x = s ∨ G.DirectedWalk x s)) ∧
    DSeparatedBy (Conditioning.ofPredicate (removeOutgoing G x) S.contains) x y

def backDoor (G : DAG n) (x y : Fin n) (S : List (Fin n)) : Bool :=
  S.all (fun s => !isDescendant G x s) && (removeOutgoing G x).dSeparated x y S == some true

theorem backDoor_iff (G : DAG n) (x y : Fin n) (S : List (Fin n)) :
    backDoor G x y S = true ↔ BackDoor G x y S := by
  simp only [backDoor, BackDoor, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    beq_iff_eq, dSeparated_true_iff_dSeparatedBy]
  constructor
  · rintro ⟨outside, separated⟩
    refine ⟨fun s member descendant => ?_, separated⟩
    have := outside s member
    rw [(isDescendant_iff G x s).mpr descendant] at this
    exact Bool.noConfusion this
  · rintro ⟨outside, separated⟩
    refine ⟨fun s member => ?_, separated⟩
    exact Bool.eq_false_iff.mpr fun h => outside s member ((isDescendant_iff G x s).mp h)

/-! ## Markov blankets (Definition 7) and the test of Theorem 2 -/

/-- Definition 7: `S'` is a sublist of `S` with `(X ⊥ S | S')_G`. -/
def IsBlanket (G : DAG n) (x : Fin n) (S S' : List (Fin n)) : Prop :=
  (∀ v ∈ S', v ∈ S) ∧ SeparatedFromList G x S S'

def isBlanket (G : DAG n) (x : Fin n) (S S' : List (Fin n)) : Bool :=
  S'.all S.contains && separatedFromList G x S S'

theorem isBlanket_iff (G : DAG n) (x : Fin n) (S S' : List (Fin n)) :
    isBlanket G x S S' = true ↔ IsBlanket G x S S' := by
  simp only [isBlanket, IsBlanket, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
    separatedFromList_iff]

/-- Section 4: remove, one at a time, a member d-separated from `x` by the others. -/
def boundaryLoop (G : DAG n) (x : Fin n) : Nat → List (Fin n) → List (Fin n)
  | 0, S => S
  | fuel + 1, S =>
    match S.find? fun s => G.dSeparated x s (S.erase s) == some true with
    | some s => boundaryLoop G x fuel (S.erase s)
    | none => S

def markovBoundary (G : DAG n) (x : Fin n) (S : List (Fin n)) : List (Fin n) :=
  boundaryLoop G x S.length S

/-- Condition 1 of Theorem 2, with `S_I` the members of `Z` that lie in `T`. -/
def conditionOne (G : DAG n) (x : Fin n) (Z T : List (Fin n)) : Bool :=
  separatedFromList G x (Z ++ T) (Z.filter T.contains)

/-- The test of Theorem 2: condition 1, or both sets satisfy the back-door criterion. -/
def cEquivalenceTest (G : DAG n) (x y : Fin n) (Z T : List (Fin n)) : Bool :=
  conditionOne G x Z T || (backDoor G x y Z && backDoor G x y T)

/-! ## Condition 1 and c-equivalence -/

variable {V : Type} [DecidableEq V]

/-- The coordinate of a vertex. -/
def coord (v : Fin n) : (Fin n → V) → V := fun ω => ω v

/-- The coordinates of the listed vertices. -/
def values (L : List (Fin n)) : (Fin n → V) → List V := fun ω => L.map ω

/-- The global Markov property for a vertex against a list. -/
def Markov (G : DAG n) (law : FiniteLaw (Fin n → V)) : Prop :=
  ∀ a (B C : List (Fin n)), SeparatedFromList G a B C →
    law.IndependentGiven (coord a) (values B) (values C)

private theorem take_triple {α : Type} (p q r : List α) :
    (p ++ q ++ r).take (p.length + q.length) = p ++ q := by
  rw [← List.length_append, List.take_left]

private theorem take_first {α : Type} (p q r : List α) : (p ++ q ++ r).take p.length = p := by
  rw [List.append_assoc, List.take_left]

private theorem drop_triple {α : Type} (p q r : List α) :
    (p ++ q ++ r).drop (p.length + q.length) = r := by
  rw [← List.length_append, List.drop_left]

/-- Theorem 2, sufficiency of condition 1. Write `Z = S_I ++ Z'` and
`T = S_I ++ T'`. If `(X ⊥ (Z' ∪ T') | S_I)_G`, then `Z ∼ T` in every
distribution with the Markov property for `G` and positive `P(x, s_I)` on the
strata of `S_I`. -/
theorem c_equivalent_of_separated (G : DAG n) (law : FiniteLaw (Fin n → V))
    (markov : Markov G law) (x y : Fin n) (common Z' T' : List (Fin n))
    (separated : SeparatedFromList G x (Z' ++ T') common)
    (overlap : Overlap law (coord x) (values common)) :
    CEquivalent law (coord x) (coord y) (values (common ++ Z')) (values (common ++ T')) := by
  have all : SeparatedFromList G x (common ++ Z' ++ T') common := by
    intro b member outside
    rw [List.append_assoc, List.mem_append] at member
    exact separated b (member.resolve_left outside) outside
  have independent := markov x _ _ all
  let split : List V → List V × List V := fun l =>
    (l.take (common.length + Z'.length), l.take common.length ++ l.drop (common.length + Z'.length))
  have pair : split ∘ values (common ++ Z' ++ T') =
      fun ω => (values (common ++ Z') ω, values (common ++ T') ω) := by
    funext ω
    have lengths : common.length + Z'.length = (common.map ω).length + (Z'.map ω).length := by
      simp only [List.length_map]
    have first : common.length = (common.map ω).length := (List.length_map _).symm
    simp only [Function.comp_apply, split, values, List.map_append]
    rw [lengths, take_triple, drop_triple, first, take_first]
  have joint := independent.map_right split
  rw [pair] at joint
  apply c_equivalent_of_common law (coord x) (coord y) _ _ (values common)
    (fun l => l.take common.length) (fun l => l.take common.length) _ _ joint overlap
  · intro ω
    simp only [values, List.map_append]
    rw [← List.length_map (f := ω), List.take_left]
  · intro ω
    simp only [values, List.map_append]
    rw [← List.length_map (f := ω), List.take_left]

end

end OpenCausalScience.Papers.PearlPaz2014.Graphical
