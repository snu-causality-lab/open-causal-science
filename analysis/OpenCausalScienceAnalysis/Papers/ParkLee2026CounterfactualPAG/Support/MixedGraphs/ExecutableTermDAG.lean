import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ExecutableDAGLookups
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CanonicalNormalizedDAG

/-! Build the one-node-per-variable DAG using only typed lookups in the
computed normal form. Its unfolded terms represent the normalized event. -/

namespace CtfLean.ExecutableTermDAG

open WorldTerms Congruence ExecutableCongruence CanonicalTermDAG CanonicalNormalizedDAG
open TermDAGEvaluation ExecutableDAGLookups NormalizedComponentAtoms
open Congruence.QuotientModel (appears_argument)

universe u v
variable {V : Type u} {Value : V → Type v} {graph : Graph V}
variable [DecidableEq V]

private def outputAt (x : V) (atom : TermAtom Value graph) : Option (Value x) :=
  if equal : atom.var = x then some (equal ▸ atom.value) else none

private theorem outputAt_eq_some (x : V) (atom : TermAtom Value graph) (a : Value x) :
    outputAt x atom = some a ↔ ∃ t : Term Value graph x, atom = ⟨x, t, a⟩ := by
  rcases atom with ⟨y, term, b⟩
  by_cases same : y = x
  · subst y
    constructor
    · intro found
      have : b = a := by simpa [outputAt] using found
      subst b
      exact ⟨term, rfl⟩
    · rintro ⟨_, eq⟩
      cases eq
      simp [outputAt]
  · constructor
    · simp [outputAt, same]
    · rintro ⟨_, eq⟩
      exact (same (congrArg TermAtom.var eq)).elim

/-- The typed value on the first query atom of the given variable, if one exists. -/
def lookupOutput (normal : List (TermAtom Value graph)) (x : V) : Option (Value x) :=
  normal.findSome? (outputAt x)

variable (normal : List (TermAtom Value graph))

omit [DecidableEq V] in
private theorem atom_appears (atom : TermAtom Value graph) (found : atom ∈ normal) : Appears normal atom.term :=
  ⟨atom, found, .inl (.root _)⟩

private theorem outputAt_unique (unique : OneNodePerVariable normal) (heads : AtomsAreMechanisms normal)
    (outputs : OutputsAgree normal) (x : V) {first second : TermAtom Value graph}
    (firstIn : first ∈ normal) (secondIn : second ∈ normal) {a b : Value x}
    (readsFirst : outputAt x first = some a) (readsSecond : outputAt x second = some b) : a = b := by
  obtain ⟨t, rfl⟩ := (outputAt_eq_some x first a).mp readsFirst
  obtain ⟨s, rfl⟩ := (outputAt_eq_some x second b).mp readsSecond
  obtain ⟨left, ht⟩ := heads _ firstIn
  obtain ⟨right, hs⟩ := heads _ secondIn
  change t = .mechanism x left at ht
  change s = .mechanism x right at hs
  have leftEntry : (⟨x, .mechanism x left, a⟩ : TermAtom Value graph) ∈ normal := by rwa [← ht]
  have rightEntry : (⟨x, .mechanism x right, b⟩ : TermAtom Value graph) ∈ normal := by rwa [← hs]
  have same := unique x left right (atom_appears normal _ leftEntry) (atom_appears normal _ rightEntry)
  exact outputs x _ a b leftEntry (by rwa [same])

theorem lookupOutput_eq_some (unique : OneNodePerVariable normal) (heads : AtomsAreMechanisms normal)
    (outputs : OutputsAgree normal) (x : V) (a : Value x) :
    lookupOutput normal x = some a ↔ ∃ t : Term Value graph x, (⟨x, t, a⟩ : TermAtom Value graph) ∈ normal := by
  constructor
  · intro found
    obtain ⟨atom, member, reads⟩ := List.exists_of_findSome?_eq_some found
    obtain ⟨t, rfl⟩ := (outputAt_eq_some x atom a).mp reads
    exact ⟨t, member⟩
  · rintro ⟨t, member⟩
    let atom : TermAtom Value graph := ⟨x, t, a⟩
    have reads : outputAt x atom = some a := (outputAt_eq_some x atom a).mpr ⟨t, rfl⟩
    cases pick : lookupOutput normal x with
    | none =>
      have nothing := (List.findSome?_eq_none_iff.mp pick) atom member
      rw [reads] at nothing
      contradiction
    | some b =>
      obtain ⟨other, otherIn, readsOther⟩ := List.exists_of_findSome?_eq_some pick
      exact congrArg some (outputAt_unique normal unique heads outputs x otherIn member readsOther reads)

variable [∀ x, DecidableEq (Value x)]
variable (parents : Parents graph)
variable (complete : ∀ (x p : V) (edge : graph.parent p x), ⟨p, edge⟩ ∈ parents x)

abbrev Retained (x : V) : Prop := (lookupMechanism parents complete normal x).isSome

local notation "Retains" => Retained normal parents complete

/-- Read the arguments from the actual finite term table of the normal form. -/
def retainedArgs (x : V) (present : Retains x) : Arguments x Value graph :=
  (lookupMechanism parents complete normal x).get present

theorem retainedArgs_appears (x : V) (present : Retains x) :
    Appears normal (.mechanism x (retainedArgs normal parents complete x present)) :=
  lookupMechanism_present parents complete normal x (Option.some_get present).symm

private def asArgument : {p : V} → (term : Term Value graph p) → Appears normal term → Argument Value Retains p
  | _, .constant _ a, _ => .named a
  | _, .mechanism p args, appears =>
    .node ((lookupMechanism_isSome parents complete normal p).mpr ⟨args, appears⟩)

/-- The computed term DAG uses concrete named arguments, computed child
membership, and typed lookups for the queried output. -/
def compiledDag : TermDAG Value graph Retains where
  args x present p edge := asArgument normal parents complete (retainedArgs normal parents complete x present p edge)
    (appears_argument (retainedArgs_appears normal parents complete x present) p edge)
  query x _ := lookupOutput normal x

local notation "Compiled" => compiledDag normal parents complete
local notation "Picked" => retainedArgs normal parents complete

private theorem unfold_argument_eq (unique : OneNodePerVariable normal) {p : V} (term : Term Value graph p)
    (appears : Appears normal term)
    (inherited : ∀ h : Retains p, TermDAG.term Compiled p h = .mechanism p (Picked p h)) :
    (match asArgument normal parents complete term appears with
    | .named a => .constant p a
    | .node h => TermDAG.term Compiled p h) = term := by
  cases term with
  | constant => rfl
  | mechanism p args =>
    simp only [asArgument]
    rw [inherited]
    exact congrArg (Term.mechanism p) (unique p _ _ (retainedArgs_appears normal parents complete p _) appears)

theorem compiledDag_term_eq (unique : OneNodePerVariable normal) (x : V) (present : Retains x) :
    TermDAG.term Compiled x present = .mechanism x (Picked x present) := by
  refine (InvImage.wf graph.rank Nat.lt_wfRel.wf).induction
    (C := fun x => ∀ h : Retains x, TermDAG.term Compiled x h = .mechanism x (Picked x h)) x ?_ present
  intro x ih present
  rw [TermDAG.term]
  apply congrArg (Term.mechanism x)
  funext p edge
  let arg := Picked x present p edge
  have presentArg : Appears normal arg := appears_argument
    (retainedArgs_appears normal parents complete x present) p edge
  have step := unfold_argument_eq normal parents complete unique arg presentArg (ih p (graph.parentBefore edge))
  have representation : (Compiled).args x present p edge = asArgument normal parents complete arg presentArg := rfl
  rw [representation]
  generalize asArgument normal parents complete arg presentArg = decoded at step ⊢
  cases decoded <;> exact step

/-- For a no-copy normal form, the computed DAG unfolds to exactly its
queried atoms, apart from list order and repetitions. -/
theorem compiledDag_represents (unique : OneNodePerVariable normal) (heads : AtomsAreMechanisms normal)
    (outputs : OutputsAgree normal) : Represents Compiled normal := by
  intro atom
  constructor
  · intro member
    obtain ⟨args, head⟩ := heads atom member
    have appears : Appears normal (.mechanism atom.var args) := head ▸ atom_appears normal atom member
    let present : Retains atom.var := (lookupMechanism_isSome parents complete normal atom.var).mpr ⟨args, appears⟩
    have same := unique atom.var _ _ (retainedArgs_appears normal parents complete atom.var present) appears
    refine ⟨atom.var, present, atom.value, ?_, ?_⟩
    · exact (lookupOutput_eq_some normal unique heads outputs atom.var atom.value).mpr ⟨atom.term, member⟩
    · rw [compiledDag_term_eq normal parents complete unique, same, ← head]
  · rintro ⟨x, present, a, required, rfl⟩
    obtain ⟨term, member⟩ := (lookupOutput_eq_some normal unique heads outputs x a).mp required
    obtain ⟨args, head⟩ := heads _ member
    change term = .mechanism x args at head
    have mechanismMember : (⟨x, .mechanism x args, a⟩ : TermAtom Value graph) ∈ normal := by rwa [← head]
    have appears := atom_appears normal _ mechanismMember
    have same := unique x _ _ (retainedArgs_appears normal parents complete x present) appears
    rw [compiledDag_term_eq normal parents complete unique, same]
    exact mechanismMember

section ActualNormalization

variable [Fintype V]
variable (atoms : List (TermAtom Value graph))

local notation "Normal" => blockAtoms atoms (fun _ => True)

/-- If exact executable normalization succeeds and finds a unique mechanism
per variable, the compiled DAG represents the canonical symbolic normal form. -/
theorem normalize_compiledDag_represents
    (output : normalizeEvent parents complete atoms = some normal)
    (noCopies : hasMechanismCopies parents complete normal = false) : Represents Compiled Normal := by
  have consistent : ¬ Inconsistent atoms := by
    intro contradicts
    have impossible := output.symm.trans ((normalizeEvent_none_iff parents complete atoms).mpr contradicts)
    cases impossible
  have member (atom : TermAtom Value graph) := normalizeEvent_eq_some_mem_iff parents complete atoms output atom
  have unique : OneNodePerVariable normal := by
    intro x left right hleft hright
    by_contra differs
    have existsCopy := (hasMechanismCopies_iff parents complete normal).mpr ⟨x, left, right, differs, hleft, hright⟩
    rw [noCopies] at existsCopy
    contradiction
  have heads : AtomsAreMechanisms normal := fun atom found =>
    normalized_heads atoms consistent atom ((member atom).mp found)
  have outputs : OutputsAgree normal := fun x t a b ha hb =>
    normalized_outputs_agree atoms consistent x t a b ((member _).mp ha) ((member _).mp hb)
  intro atom
  exact (member atom).symm.trans (compiledDag_represents normal parents complete unique heads outputs atom)

end ActualNormalization

#print axioms lookupOutput_eq_some
#print axioms compiledDag_represents
#print axioms normalize_compiledDag_represents

end CtfLean.ExecutableTermDAG
