import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.TermDAGAncestors
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CongruenceCompleteness

/-! Build the typed DAG from exactly the mechanism subterms of its query.
The no-copy condition makes the one-node-per-variable representation exact. -/

namespace CtfLean.CanonicalTermDAG

open WorldTerms Congruence TermDAGEvaluation RecordTermEmbedding TermDAGAncestors
open Congruence.QuotientModel (appears_argument)

universe u v
variable {V : Type u} {Value : V → Type v} {graph : Graph V}
variable (atoms : List (TermAtom Value graph))

abbrev HasNode (x : V) : Prop :=
  ∃ args : (p : V) → graph.parent p x → Term Value graph p, Appears atoms (.mechanism x args)

def OneNodePerVariable : Prop :=
  ∀ (x : V) (left right : (p : V) → graph.parent p x → Term Value graph p),
    Appears atoms (.mechanism x left) → Appears atoms (.mechanism x right) → left = right

def AtomsAreMechanisms : Prop :=
  ∀ atom ∈ atoms, ∃ args : (p : V) → graph.parent p atom.var → Term Value graph p,
    atom.term = .mechanism atom.var args

def OutputsAgree : Prop :=
  ∀ (x : V) (term : Term Value graph x) (a b : Value x),
    (⟨x, term, a⟩ : TermAtom Value graph) ∈ atoms →
    (⟨x, term, b⟩ : TermAtom Value graph) ∈ atoms → a = b

private noncomputable def chosenArgs (x : V) (present : HasNode atoms x) :
    (p : V) → graph.parent p x → Term Value graph p :=
  Classical.choose present

private theorem chosen_appears (x : V) (present : HasNode atoms x) :
    Appears atoms (.mechanism x (chosenArgs atoms x present)) :=
  Classical.choose_spec present

private def makeArgument : {p : V} → (term : Term Value graph p) → Appears atoms term →
    Argument Value (HasNode atoms) p
  | _, .constant _ a, _ => .named a
  | _, .mechanism _ args, appears => .node ⟨args, appears⟩

private noncomputable def queried (x : V) (present : HasNode atoms x) : Option (Value x) := by
  classical
  exact if someValue : ∃ a, (⟨x, .mechanism x (chosenArgs atoms x present), a⟩ : TermAtom Value graph) ∈ atoms
    then some (Classical.choose someValue) else none

/-- All and only the occurring mechanism subterms are retained. On the
no-copy branch, choosing any occurring term of each variable is canonical. -/
noncomputable def canonical : TermDAG Value graph (HasNode atoms) where
  args x present p edge := makeArgument atoms (chosenArgs atoms x present p edge)
    (appears_argument (chosen_appears atoms x present) p edge)
  query := queried atoms

private theorem query_eq_iff (agrees : OutputsAgree atoms) (x : V)
    (present : HasNode atoms x) (a : Value x) :
    (canonical atoms).query x present = some a ↔
      (⟨x, .mechanism x (chosenArgs atoms x present), a⟩ : TermAtom Value graph) ∈ atoms := by
  change queried atoms x present = some a ↔ _
  unfold queried
  split
  · rename_i someValue
    constructor
    · intro equal
      exact (Option.some.inj equal) ▸ Classical.choose_spec someValue
    · intro accepted
      exact congrArg some (agrees x _ _ a (Classical.choose_spec someValue) accepted)
  · rename_i none
    constructor
    · intro impossible
      cases impossible
    · intro accepted
      exact (none ⟨a, accepted⟩).elim

private theorem term_of_chosen_argument (unique : OneNodePerVariable atoms)
    {p : V} (term : Term Value graph p) (present : Appears atoms term)
    (preserves : ∀ h : HasNode atoms p, (canonical atoms).term p h = .mechanism p (chosenArgs atoms p h)) :
    (match makeArgument atoms term present with
    | .named a => .constant p a
    | .node h => (canonical atoms).term p h) = term := by
  cases term with
  | constant => rfl
  | mechanism p args =>
    simp only [makeArgument]
    rw [preserves]
    exact congrArg (Term.mechanism p)
      (unique p _ _ (chosen_appears atoms p _) present)

theorem canonical_term_eq (unique : OneNodePerVariable atoms) (x : V)
    (present : HasNode atoms x) :
    (canonical atoms).term x present = .mechanism x (chosenArgs atoms x present) := by
  revert present
  refine (InvImage.wf graph.rank Nat.lt_wfRel.wf).induction (C := fun x => ∀ h : HasNode atoms x,
    (canonical atoms).term x h = .mechanism x (chosenArgs atoms x h)) x ?_
  intro x ih present
  rw [TermDAG.term]
  apply congrArg (Term.mechanism x)
  funext p edge
  let original := chosenArgs atoms x present p edge
  have appears : Appears atoms original := appears_argument (chosen_appears atoms x present) p edge
  have verifies := term_of_chosen_argument atoms unique original appears (ih p (graph.parentBefore edge))
  have sameArg : (canonical atoms).args x present p edge = makeArgument atoms original appears := rfl
  rw [sameArg]
  cases child : makeArgument atoms original appears with
  | named a => simpa only [child] using verifies
  | node hp => simpa only [child] using verifies

theorem canonical_retained_term_appears (unique : OneNodePerVariable atoms) (x : V)
    (present : HasNode atoms x) : Appears atoms ((canonical atoms).term x present) := by
  rw [canonical_term_eq atoms unique]
  exact chosen_appears atoms x present

theorem canonical_represents (unique : OneNodePerVariable atoms)
    (heads : AtomsAreMechanisms atoms) (outputs : OutputsAgree atoms) :
    Represents (canonical atoms) atoms := by
  intro atom
  constructor
  · intro member
    obtain ⟨args, head⟩ := heads atom member
    have appears : Appears atoms (.mechanism atom.var args) := by
      rw [← head]
      exact ⟨atom, member, Or.inl (.root _)⟩
    let present : HasNode atoms atom.var := ⟨args, appears⟩
    have sameArgs := unique atom.var (chosenArgs atoms atom.var present) args
      (chosen_appears atoms atom.var present) appears
    have found : (⟨atom.var, .mechanism atom.var (chosenArgs atoms atom.var present), atom.value⟩ :
        TermAtom Value graph) ∈ atoms := by
      rw [sameArgs, ← head]
      exact member
    refine ⟨atom.var, present, atom.value, (query_eq_iff atoms outputs atom.var present atom.value).mpr found, ?_⟩
    rw [canonical_term_eq atoms unique, sameArgs, ← head]
  · rintro ⟨x, present, value, queried, rfl⟩
    rw [canonical_term_eq atoms unique]
    exact (query_eq_iff atoms outputs x present value).mp queried

/-- Since the canonical nodes are enumerated from occurring subterms,
every retained node has a path of node-argument edges to a queried node. -/
theorem canonical_all_nodes_reach_query (unique : OneNodePerVariable atoms)
    (heads : AtomsAreMechanisms atoms) (outputs : OutputsAgree atoms) :
    ∀ x (present : HasNode atoms x), ReachesQuery (canonical atoms) x present :=
  fun x present => reaches_of_appears (canonical atoms) atoms
    (canonical_represents atoms unique heads outputs) (canonical_retained_term_appears atoms unique x present)

#print axioms canonical_term_eq
#print axioms canonical_represents
#print axioms canonical_all_nodes_reach_query

end CtfLean.CanonicalTermDAG
