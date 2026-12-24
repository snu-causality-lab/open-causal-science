import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ExecutableNormalizationBridge

/-! Select the mechanism subterm and the queried value of each variable
using the computed term table and normalized atom list. -/

namespace CtfLean.ExecutableDAGLookups

open WorldTerms Congruence ExecutableCongruence CanonicalTermDAG NormalizedComponentAtoms

universe u v
variable {V : Type u} {Value : V → Type v} {graph : Graph V}
variable [DecidableEq V]

abbrev Arguments (x : V) (Value : V → Type v) (graph : Graph V) :=
  (p : V) → graph.parent p x → Term Value graph p

private def argumentsAt (x : V) : TermKey Value graph → Option (Arguments x Value graph)
  | ⟨_, .constant _ _⟩ => none
  | ⟨y, .mechanism _ args⟩ =>
    if same : y = x then some (same ▸ args) else none

private theorem argumentsAt_eq_some {key : TermKey Value graph} {x : V} {args : Arguments x Value graph} :
    argumentsAt x key = some args ↔ key = ⟨x, .mechanism x args⟩ := by
  rcases key with ⟨y, term⟩
  cases term with
  | constant y a =>
    constructor
    · simp [argumentsAt]
    · intro impossible
      cases impossible
  | mechanism y found =>
    by_cases same : y = x
    · subst y
      constructor
      · intro equal
        have : found = args := by simpa [argumentsAt] using equal
        rw [this]
      · intro equal
        cases equal
        simp [argumentsAt]
    · constructor
      · simp [argumentsAt, same]
      · intro equal
        exact (same (congrArg Sigma.fst equal)).elim

variable [∀ x, DecidableEq (Value x)]
variable (parents : Parents graph)
variable (complete : ∀ (x p : V) (edge : graph.parent p x), ⟨p, edge⟩ ∈ parents x)
variable (normal : List (TermAtom Value graph))

/-- The computed subterm table supplies the arguments of the first listed
mechanism of a variable. On a no-copy input, this is its unique mechanism. -/
def lookupMechanism (x : V) : Option (Arguments x Value graph) :=
  (eventKeys parents complete normal).findSome? (argumentsAt x)

theorem lookupMechanism_present (x : V) {args : Arguments x Value graph}
    (found : lookupMechanism parents complete normal x = some args) :
    Appears normal (.mechanism x args) := by
  obtain ⟨key, member, decoded⟩ := List.exists_of_findSome?_eq_some found
  rw [argumentsAt_eq_some.mp decoded] at member
  exact (mem_eventKeys parents complete normal (.mechanism x args)).mp member

theorem lookupMechanism_isSome (x : V) :
    (lookupMechanism parents complete normal x).isSome ↔ HasNode normal x := by
  constructor
  · intro found
    obtain ⟨args, lookup⟩ := Option.isSome_iff_exists.mp found
    exact ⟨args, lookupMechanism_present parents complete normal x lookup⟩
  · rintro ⟨args, appears⟩
    refine List.findSome?_isSome_iff.mpr ⟨⟨x, .mechanism x args⟩,
      (mem_eventKeys parents complete normal (.mechanism x args)).mpr appears, ?_⟩
    exact Option.isSome_iff_exists.mpr ⟨args, argumentsAt_eq_some.mpr rfl⟩

/-- Filter a given vertex enumeration to the mechanism nodes in the
normal form. This includes unqueried mechanism subterms and omits names. -/
def retainedVertices (vertices : List V) : List V :=
  vertices.filter fun x => (lookupMechanism parents complete normal x).isSome

theorem mem_retainedVertices (vertices : List V) (covers : ∀ x, x ∈ vertices) (x : V) :
    x ∈ retainedVertices parents complete normal vertices ↔ HasNode normal x := by
  simp only [retainedVertices, List.mem_filter, covers x, true_and, lookupMechanism_isSome]

section Normalized

variable [Fintype V]
variable (atoms : List (TermAtom Value graph))

theorem normalize_retainedVertices (vertices : List V) (covers : ∀ x, x ∈ vertices)
    (output : normalizeEvent parents complete atoms = some normal) (x : V) :
    x ∈ retainedVertices parents complete normal vertices ↔ HasNode (blockAtoms atoms (fun _ => True)) x := by
  rw [mem_retainedVertices parents complete normal vertices covers x]
  have membership (a : TermAtom Value graph) := normalizeEvent_eq_some_mem_iff parents complete atoms output a
  constructor
  · rintro ⟨args, atom, member, subterm⟩
    exact ⟨args, atom, (membership atom).mp member, subterm⟩
  · rintro ⟨args, atom, member, subterm⟩
    exact ⟨args, atom, (membership atom).mpr member, subterm⟩

end Normalized

#print axioms lookupMechanism_isSome
#print axioms normalize_retainedVertices

end CtfLean.ExecutableDAGLookups
