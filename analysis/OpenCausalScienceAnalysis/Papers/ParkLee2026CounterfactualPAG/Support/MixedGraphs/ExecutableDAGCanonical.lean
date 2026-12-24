import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ExecutableTermDAG

/-! Transport the compiled DAG to the canonical retained predicate. The two
DAGs have the same typed child arguments and queried values. -/

namespace CtfLean.ExecutableDAGCanonical

open WorldTerms Congruence ExecutableCongruence CanonicalTermDAG CanonicalNormalizedDAG
open TermDAGEvaluation ExecutableDAGLookups ExecutableTermDAG NormalizedComponentAtoms

universe u v
variable {V : Type u} {Value : V → Type v} {graph : Graph V}

private def expandArgument {retained : V → Prop} (dag : TermDAG Value graph retained)
    {x : V} : Argument Value retained x → Term Value graph x
  | .named a => .constant x a
  | .node h => dag.term x h

private theorem expandArgument_injective {retained : V → Prop} (dag : TermDAG Value graph retained)
    (x : V) : Function.Injective (expandArgument dag (x := x)) := by
  intro first second equal
  cases first with
  | named a =>
    cases second with
    | named b =>
      change Term.constant x a = Term.constant x b at equal
      cases equal
      rfl
    | node h =>
      change Term.constant x a = dag.term x h at equal
      rw [TermDAG.term] at equal
      cases equal
  | node first =>
    cases second with
    | named a =>
      change dag.term x first = Term.constant x a at equal
      rw [TermDAG.term] at equal
      cases equal
    | node second => rfl

private theorem term_expand {retained : V → Prop} (dag : TermDAG Value graph retained)
    (x : V) (hx : retained x) : dag.term x hx = .mechanism x (fun p edge =>
      expandArgument dag (dag.args x hx p edge)) := by
  rw [TermDAG.term]
  apply congrArg (Term.mechanism x)
  funext p edge
  generalize dag.args x hx p edge = input
  cases input <;> rfl

private theorem mechanism_args_eq {x : V}
    {left right : (p : V) → graph.parent p x → Term Value graph p}
    (same : Term.mechanism x left = Term.mechanism x right) : left = right := by
  cases same
  rfl

private theorem query_transfer {retained : V → Prop} (left right : TermDAG Value graph retained)
    (atoms : List (TermAtom Value graph)) (leftRep : Represents left atoms) (rightRep : Represents right atoms)
    (x : V) (hx : retained x) (a : Value x) (leftQuery : left.query x hx = some a) : right.query x hx = some a := by
  let selected : TermAtom Value graph := ⟨x, left.term x hx, a⟩
  have member : selected ∈ atoms := (leftRep selected).mpr ⟨x, hx, a, leftQuery, rfl⟩
  obtain ⟨y, hy, b, rightQuery, equal⟩ := (rightRep selected).mp member
  have vertexEq : x = y := congrArg TermAtom.var equal
  subst y
  classical
  let read (atom : TermAtom Value graph) : Option (Value x) :=
    if same : atom.var = x then some (same ▸ atom.value) else none
  have equalValues : some a = some b := by simpa [read, selected] using congrArg read equal
  exact rightQuery.trans (congrArg some (Option.some.inj equalValues).symm)

/-- A typed DAG is determined by its unfolded terms and its represented
list of queried atoms. -/
theorem same_dag_of_unfolded_terms {retained : V → Prop} (left right : TermDAG Value graph retained)
    (atoms : List (TermAtom Value graph)) (leftRep : Represents left atoms) (rightRep : Represents right atoms)
    (same : ∀ x hx, left.term x hx = right.term x hx) : left = right := by
  have arguments : left.args = right.args := by
    funext x hx p edge
    have unfolded := (term_expand left x hx).symm.trans ((same x hx).trans (term_expand right x hx))
    have children := mechanism_args_eq unfolded
    have atSlot := congrFun (congrFun children p) edge
    have translate (arg : Argument Value retained p) : expandArgument left arg = expandArgument right arg := by
      cases arg with
      | named => rfl
      | node hp => exact same p hp
    apply expandArgument_injective right p
    exact (translate _).symm.trans atSlot
  have queries : left.query = right.query := by
    funext x hx
    apply Option.eq_of_eq_some
    intro a
    exact ⟨query_transfer left right atoms leftRep rightRep x hx a,
      query_transfer right left atoms rightRep leftRep x hx a⟩
  rcases left with ⟨leftArgs, leftValues⟩
  rcases right with ⟨rightArgs, rightValues⟩
  exact congrArg₂ TermDAG.mk arguments queries

private def transport {left right : V → Prop} (equal : left = right) (dag : TermDAG Value graph left) :
    TermDAG Value graph right := cast (congrArg (TermDAG Value graph) equal) dag

private theorem transport_term {left right : V → Prop} (equal : left = right) (dag : TermDAG Value graph left)
    (x : V) (hx : right x) : (transport equal dag).term x hx = dag.term x (Eq.mpr (congrFun equal x) hx) := by
  cases equal
  rfl

private theorem transport_represents {left right : V → Prop} (equal : left = right) (dag : TermDAG Value graph left)
    (atoms : List (TermAtom Value graph)) : Represents (transport equal dag) atoms ↔ Represents dag atoms := by
  cases equal
  rfl

variable [DecidableEq V] [∀ x, DecidableEq (Value x)] [Fintype V]
variable (parents : Parents graph)
variable (complete : ∀ (x p : V) (edge : graph.parent p x), ⟨p, edge⟩ ∈ parents x)
variable (atoms normal : List (TermAtom Value graph))

local notation "Normal" => blockAtoms atoms (fun _ => True)
local notation "Computed" => compiledDag normal parents complete

private theorem normalize_appears {x : V} (term : Term Value graph x)
    (output : normalizeEvent parents complete atoms = some normal) : Appears normal term ↔ Appears Normal term := by
  have membership := normalizeEvent_eq_some_mem_iff parents complete atoms output
  constructor
  · rintro ⟨atom, found, subterm⟩
    exact ⟨atom, (membership atom).mp found, subterm⟩
  · rintro ⟨atom, found, subterm⟩
    exact ⟨atom, (membership atom).mpr found, subterm⟩

/-- The computed predicate used by `compiledDag` is the retained predicate
used by the semantic unconditional theorem. -/
theorem normalize_retained_eq (output : normalizeEvent parents complete atoms = some normal) :
    Retained normal parents complete = HasNode Normal := by
  funext x
  apply propext
  rw [show Retained normal parents complete x ↔ HasNode normal x from lookupMechanism_isSome parents complete normal x]
  exact exists_congr fun args => normalize_appears parents complete atoms normal (.mechanism x args) output

/-- On the accepted no-copy branch, the executable DAG is precisely the
canonical symbolic DAG after replacing the equivalent retained predicate. -/
theorem normalize_compiledDag_eq_canonical
    (output : normalizeEvent parents complete atoms = some normal)
    (noCopies : hasMechanismCopies parents complete normal = false) :
    cast (congrArg (TermDAG Value graph) (normalize_retained_eq parents complete atoms normal output)) Computed =
      canonical Normal := by
  have consistent : ¬ Inconsistent atoms := by
    intro inconsistent
    have contradiction := output.symm.trans ((normalizeEvent_none_iff parents complete atoms).mpr inconsistent)
    cases contradiction
  have unique : OneNodePerVariable Normal := by
    by_contra copies
    have repeated := (normalizeEvent_detects_mechanism_copies parents complete atoms output).mpr copies
    rw [noCopies] at repeated
    contradiction
  have stable {x : V} (term : Term Value graph x) := normalize_appears parents complete atoms normal term output
  have uniqueComputed : OneNodePerVariable normal := fun x first second pa pb =>
    unique x first second ((stable _).mp pa) ((stable _).mp pb)
  let alignment := normalize_retained_eq parents complete atoms normal output
  change transport alignment Computed = canonical Normal
  have leftRep := (transport_represents alignment Computed Normal).mpr
    (normalize_compiledDag_represents normal parents complete atoms output noCopies)
  have rightRep := (normalized_canonical_dag atoms consistent unique).1
  apply same_dag_of_unfolded_terms _ _ Normal leftRep rightRep
  intro x present
  let original : Retained normal parents complete x := Eq.mpr (congrFun alignment x) present
  have sourceAppears := (stable _).mp (retainedArgs_appears normal parents complete x original)
  have canonicalAppears := canonical_retained_term_appears Normal unique x present
  rw [canonical_term_eq Normal unique] at canonicalAppears
  rw [transport_term, compiledDag_term_eq normal parents complete uniqueComputed, canonical_term_eq Normal unique]
  exact congrArg (Term.mechanism x) (unique x _ _ sourceAppears canonicalAppears)

#print axioms same_dag_of_unfolded_terms
#print axioms normalize_retained_eq
#print axioms normalize_compiledDag_eq_canonical

end CtfLean.ExecutableDAGCanonical
