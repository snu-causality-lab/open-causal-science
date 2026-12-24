import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ExecutableTermTable

/-!
# Executable forced values and normalization

A term is forced when its matrix row reaches a name of the same sort. On a
consistent event all reachable names agree, so taking the first is sufficient.
The output is either the inconsistent branch or a list of normalized atoms.
-/

namespace CtfLean.ExecutableCongruence

open WorldTerms Congruence

universe u v w

variable {Var : Type u} {Value : Var → Type v} {graph : Graph Var}
variable [DecidableEq Var]

private def namedValue (x : Var) : TermKey Value graph → Option (Value x)
  | ⟨y, .constant _ name⟩ =>
    if equal : y = x then some (equal ▸ name) else none
  | ⟨_, .mechanism _ _⟩ => none

private theorem namedValue_iff {x : Var} {a : Value x} {key : TermKey Value graph} :
    namedValue x key = some a ↔ key = ⟨x, .constant x a⟩ := by
  rcases key with ⟨y, term⟩
  cases term with
  | constant y b =>
    by_cases same : y = x
    · subst y
      constructor
      · intro equal
        have valueEq : b = a := by simpa [namedValue] using equal
        rw [valueEq]
      · intro equal
        cases equal
        simp [namedValue]
    · constructor
      · simp [namedValue, same]
      · intro equal
        exact (same (congrArg Sigma.fst equal)).elim
  | mechanism y args =>
    constructor
    · simp [namedValue]
    · intro equal
      cases equal

private def candidate {n : Nat} (matrix : Matrix n) (key : Fin n → TermKey Value graph)
    (i : Fin n) (x : Var) (j : Fin n) : Option (Value x) :=
  if matrix.read i j then namedValue x (key j) else none

private theorem candidate_iff {n : Nat} {matrix : Matrix n} {key : Fin n → TermKey Value graph}
    {i j : Fin n} {x : Var} {a : Value x} :
    candidate matrix key i x j = some a ↔
      matrix.read i j = true ∧ key j = ⟨x, .constant x a⟩ := by
  unfold candidate
  split
  · simp [namedValue_iff, *]
  · simp [*]

variable [∀ x, DecidableEq (Value x)]
variable (parents : Parents graph)
variable (complete : ∀ (x p : Var) (edge : graph.parent p x), ⟨p, edge⟩ ∈ parents x)
variable (atoms : List (TermAtom Value graph))

/-- Read the unique forced value on a consistent event, or none if the
term is absent or its class contains no name. -/
def executableForcedValue : ForcedValue Value graph := by
  let table := ofAtoms parents complete atoms
  let matrix := closure table.rules
  exact fun {x} term => (findEventIndex parents complete atoms ⟨x, term⟩).bind fun i =>
    (List.finRange _).findSome? (candidate matrix table.key i x)

/-- On a consistent event the executable lookup implements the selection
used by the semantic normalization theorem. -/
theorem executableForcedValue_correct (consistent : ¬ Inconsistent atoms) :
    IsSelection atoms (executableForcedValue parents complete atoms) := by
  intro x term a
  let table := ofAtoms parents complete atoms
  let matrix := closure table.rules
  change (findEventIndex parents complete atoms ⟨x, term⟩).bind (fun i =>
    (List.finRange _).findSome? (candidate matrix table.key i x)) = some a ↔ _
  have lookUp (t : Term Value graph x) (present : Appears atoms t) :
      ∃ i, findEventIndex parents complete atoms ⟨x, t⟩ = some i ∧ table.key i = ⟨x, t⟩ := by
    obtain ⟨i, key⟩ := (table.covers t).mp present
    exact ⟨i, (findEventIndex_iff parents complete atoms).mpr key, key⟩
  cases findEq : findEventIndex parents complete atoms ⟨x, term⟩ with
  | none =>
    constructor
    · simp
    · intro derives
      obtain ⟨i, found, _⟩ := lookUp term (derives_appears derives).1
      rw [findEq] at found
      contradiction
  | some i =>
    have leftKey := (findEventIndex_iff parents complete atoms).mp findEq
    change (List.finRange _).findSome? (candidate matrix table.key i x) = some a ↔ _
    constructor
    · intro found
      obtain ⟨j, _, observed⟩ := List.exists_of_findSome?_eq_some found
      obtain ⟨equal, rightKey⟩ := candidate_iff.mp observed
      exact (table.closure_iff leftKey rightKey).mp equal
    · intro derives
      obtain ⟨j, _, rightKey⟩ := lookUp (.constant x a) (derives_appears derives).2
      have observed := candidate_iff.mpr
        ⟨(table.closure_iff leftKey rightKey).mpr derives, rightKey⟩
      cases chosen : (List.finRange _).findSome? (candidate matrix table.key i x) with
      | none =>
        have no := (List.findSome?_eq_none_iff.mp chosen) j (List.mem_finRange j)
        rw [observed] at no
        contradiction
      | some b =>
        obtain ⟨k, _, other⟩ := List.exists_of_findSome?_eq_some chosen
        obtain ⟨equal, bKey⟩ := candidate_iff.mp other
        exact congrArg some (forced_value_unique consistent (table.closure_iff leftKey bKey |>.mp equal)
          derives)

private def atomDecidableEq : DecidableEq (TermAtom Value graph) :=
  letI := keyDecidableEq (Value := Value) parents complete
  fun left right =>
    decidable_of_iff
      ((⟨left.var, left.term⟩ : TermKey Value graph) = ⟨right.var, right.term⟩ ∧
        (⟨left.var, .constant left.var left.value⟩ : TermKey Value graph) =
          ⟨right.var, .constant right.var right.value⟩)
      (by
        constructor
        · rcases left with ⟨x, a, leftValue⟩
          rcases right with ⟨y, b, rightValue⟩
          rintro ⟨termsEq, namesEq⟩
          cases termsEq
          cases namesEq
          rfl
        · rintro rfl
          exact ⟨rfl, rfl⟩)

private def normalizeKey (selected : ForcedValue Value graph) :
    TermKey Value graph → Option (TermAtom Value graph)
  | ⟨_, .constant _ _⟩ => none
  | ⟨x, .mechanism _ args⟩ =>
    let term := Term.mechanism x args
    (selected term).map fun value => ⟨x, normalizeProper selected term, value⟩

private def retainedAtoms : List (TermAtom Value graph) :=
  letI := atomDecidableEq (Value := Value) parents complete
  deduplicate ((eventKeys parents complete atoms).filterMap
    (normalizeKey (executableForcedValue parents complete atoms)))

/-- Return the inconsistent branch or the retained equations with their
maximal forced proper subterms replaced and repeated atoms removed. -/
def normalizeEvent : Option (List (TermAtom Value graph)) :=
  if (ofAtoms parents complete atoms).inconsistent then none
  else some (retainedAtoms parents complete atoms)

theorem normalizeEvent_nodup {retained : List (TermAtom Value graph)}
    (output : normalizeEvent parents complete atoms = some retained) : retained.Nodup := by
  unfold normalizeEvent at output
  split at output
  · contradiction
  · rw [← Option.some.inj output]
    exact @deduplicate_nodup _ (atomDecidableEq parents complete) _

private theorem retainedAtoms_mem_iff (consistent : ¬ Inconsistent atoms)
    (atom : TermAtom Value graph) :
    atom ∈ retainedAtoms parents complete atoms ↔
      ∃ (x : Var) (args : (p : Var) → graph.parent p x → Term Value graph p) (a : Value x),
        executableForcedValue parents complete atoms (.mechanism x args) = some a ∧
        (⟨x, normalizeProper (executableForcedValue parents complete atoms) (.mechanism x args), a⟩ :
          TermAtom Value graph) = atom := by
  let selected : ForcedValue Value graph := executableForcedValue parents complete atoms
  letI := atomDecidableEq (Value := Value) parents complete
  change atom ∈ deduplicate ((eventKeys parents complete atoms).filterMap (normalizeKey selected)) ↔ _
  rw [mem_deduplicate, List.mem_filterMap]
  constructor
  · rintro ⟨⟨x, term⟩, _, emitted⟩
    cases term with
    | constant x value => simp [normalizeKey] at emitted
    | mechanism x args =>
      cases chosen : selected (.mechanism x args) with
      | none => simp [normalizeKey, chosen] at emitted
      | some value =>
        have equal : (⟨x, normalizeProper selected (.mechanism x args), value⟩ :
            TermAtom Value graph) = atom := by simpa [normalizeKey, chosen] using emitted
        exact ⟨x, args, value, chosen, equal⟩
  · rintro ⟨x, args, value, chosen, rfl⟩
    let term := Term.mechanism x args
    have derives := (executableForcedValue_correct parents complete atoms consistent term value).mp chosen
    have occurs : (⟨x, term⟩ : TermKey Value graph) ∈ eventKeys parents complete atoms :=
      (mem_eventKeys parents complete atoms term).mpr (derives_appears derives).1
    change selected term = some value at chosen
    refine ⟨⟨x, term⟩, occurs, ?_⟩
    change (selected term).map (fun a => TermAtom.mk x (normalizeProper selected term) a) =
      some (TermAtom.mk x (normalizeProper selected term) value)
    rw [chosen]
    rfl

private theorem retainedAtoms_holds_iff {Exo : Type w}
    (model : Model Value Exo graph) (state : Exo) (consistent : ¬ Inconsistent atoms) :
    termEventHolds model state (retainedAtoms parents complete atoms) ↔
      normalizedEventHolds model state (executableForcedValue parents complete atoms) := by
  constructor
  · intro holds x args value chosen
    exact holds _ ((retainedAtoms_mem_iff parents complete atoms consistent _).mpr
      ⟨x, args, value, chosen, rfl⟩)
  · intro holds atom member
    obtain ⟨x, args, value, chosen, rfl⟩ :=
      (retainedAtoms_mem_iff parents complete atoms consistent _).mp member
    exact holds x args value chosen

theorem normalizeEvent_none_iff :
    normalizeEvent parents complete atoms = none ↔ Inconsistent atoms := by
  rw [← (ofAtoms parents complete atoms).inconsistent_iff]
  by_cases bad : (ofAtoms parents complete atoms).inconsistent = true <;>
    simp [normalizeEvent, bad]

/-- The computed list contains exactly the forced equations with their
maximal forced proper subterms replaced, independent of the list order. -/
theorem normalizeEvent_mem_iff (consistent : ¬ Inconsistent atoms)
    {normal : List (TermAtom Value graph)}
    (output : normalizeEvent parents complete atoms = some normal) (atom : TermAtom Value graph) :
    atom ∈ normal ↔
      ∃ (x : Var) (args : (p : Var) → graph.parent p x → Term Value graph p) (a : Value x),
        chooseForcedValue atoms (.mechanism x args) = some a ∧
        (⟨x, normalizeProper (chooseForcedValue atoms) (.mechanism x args), a⟩ :
          TermAtom Value graph) = atom := by
  have good : (ofAtoms parents complete atoms).inconsistent ≠ true :=
    fun bad => consistent ((ofAtoms parents complete atoms).inconsistent_iff.mp bad)
  simp only [normalizeEvent, ite_eq_right good, Option.some.injEq] at output
  rw [← output, retainedAtoms_mem_iff parents complete atoms consistent]
  have same : @executableForcedValue Var Value graph _ _ parents complete atoms =
      @chooseForcedValue Var Value graph atoms := by
    funext x term
    apply Option.eq_of_eq_some
    intro value
    exact (executableForcedValue_correct parents complete atoms consistent term value).trans
      (chooseForcedValue_correct consistent term value).symm
  simp only [same]

/-- The computed normal form denotes exactly the input event pointwise. -/
theorem normalizeEvent_holds_iff {Exo : Type w} (model : Model Value Exo graph) (state : Exo) :
    (match normalizeEvent parents complete atoms with
      | none => False
      | some normal => termEventHolds model state normal) ↔ termEventHolds model state atoms := by
  by_cases bad : (ofAtoms parents complete atoms).inconsistent = true
  · simp only [normalizeEvent, ite_eq_left bad]
    exact ⟨False.elim, not_holds_of_inconsistent model state
      ((ofAtoms parents complete atoms).inconsistent_iff.mp bad)⟩
  · simp only [normalizeEvent, ite_eq_right bad]
    have consistent : ¬ Inconsistent atoms := fun inconsistent =>
      bad ((ofAtoms parents complete atoms).inconsistent_iff.mpr inconsistent)
    exact (retainedAtoms_holds_iff parents complete atoms model state consistent).trans
      (normalized_event_iff model state consistent _
        (executableForcedValue_correct parents complete atoms consistent)).symm

#print axioms executableForcedValue_correct
#print axioms normalizeEvent_nodup
#print axioms normalizeEvent_holds_iff
#print axioms normalizeEvent_none_iff
#print axioms normalizeEvent_mem_iff

end CtfLean.ExecutableCongruence
