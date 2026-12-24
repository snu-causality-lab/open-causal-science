import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.FreshTermDAG
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CongruenceCompleteness

/-!
# The shared term DAG of a normalized Evidence conjunction

Only distinct mechanism subterms occur as nodes. Retained atom roots carry
their required names. Structurally normalized atoms have mechanism roots
and no queried proper subterm.
-/

namespace CtfLean.NormalizedAtomDAG

open WorldTerms Congruence FreshTermDAG
open Congruence.QuotientModel (appears_argument Carrier finite_carrier)

universe u v

variable {V : Type u} {Name : V → Type v} {graph : Graph V}
variable (atoms : List (TermAtom Name graph))

abbrev Arguments (x : V) := (p : V) → graph.parent p x → Term Name graph p

abbrev Node (x : V) := {args : Arguments (Name := Name) (graph := graph) x //
  Appears atoms (.mechanism x args)}

def required (x : V) (node : Node atoms x) (a : Name x) : Prop :=
  (⟨x, .mechanism x node.val, a⟩ : TermAtom Name graph) ∈ atoms

/-- The structural condition imposed by replacing forced proper subterms. -/
def NoQueriedArgument : Prop :=
  ∀ x (node : Node atoms x) p (edge : graph.parent p x) (child : Node atoms p),
    node.val p edge = .mechanism p child.val → ∀ a, ¬ required atoms p child a

/-- Each syntactically shared root requests a unique name. -/
def CoherentRoots : Prop :=
  ∀ x (node : Node atoms x) a b, required atoms x node a → required atoms x node b → a = b

theorem coherent_of_consistent (consistent : ¬ Inconsistent atoms) : CoherentRoots atoms :=
  fun _ _ _ _ left right => forced_value_unique consistent (.hypothesis _ left) (.hypothesis _ right)

noncomputable def requested (x : V) (node : Node atoms x) : Option (Name x) := by
  classical
  exact if h : ∃ a, required atoms x node a then some (Classical.choose h) else none

theorem requested_iff_coherent (coherence : CoherentRoots atoms) (x : V) (node : Node atoms x) (a : Name x) :
    requested atoms x node = some a ↔ required atoms x node a := by
  classical
  unfold requested
  split
  · rename_i has
    have chosen := Classical.choose_spec has
    constructor
    · intro eq
      exact Option.some.inj eq ▸ chosen
    · intro wanted
      exact congrArg some (coherence x node _ _ chosen wanted)
  · rename_i absent
    constructor
    · intro h
      cases h
    · intro wanted
      exact (absent ⟨a, wanted⟩).elim

theorem requested_iff (consistent : ¬ Inconsistent atoms) (x : V) (node : Node atoms x) (a : Name x) :
    requested atoms x node = some a ↔ required atoms x node a :=
  requested_iff_coherent atoms (coherent_of_consistent atoms consistent) x node a

private def decode (p : V) : Name p ⊕ Node atoms p → Term Name graph p
  | .inl a => .constant p a
  | .inr child => .mechanism p child.val

private def parse {p : V} (t : Term Name graph p) (appears : Appears atoms t) :
    Name p ⊕ Node atoms p :=
  match t with
  | .constant _ a => .inl a
  | .mechanism _ args => .inr ⟨args, appears⟩

private theorem decode_parse {p : V} (t : Term Name graph p) (appears : Appears atoms t) :
    decode atoms p (parse atoms t appears) = t := by
  cases t <;> rfl

private def argument (x : V) (node : Node atoms x) (p : V) (edge : graph.parent p x) :
    Name p ⊕ Node atoms p :=
  parse atoms (node.val p edge) (appears_argument node.property p edge)

private theorem argument_eq_child {x p : V} (node : Node atoms x) (edge : graph.parent p x)
    (child : Node atoms p) (same : node.val p edge = .mechanism p child.val) :
    argument atoms x node p edge = .inr child := by
  have parsed (t : Term Name graph p) (eq : t = .mechanism p child.val)
      (present : Appears atoms t) : parse atoms t present = .inr child := by
    subst t
    rfl
  exact parsed _ same _

/-- Syntactic sharing and the absence of queried proper subterms supply all
the local invariants of the repeated-node DAG. -/
noncomputable def ofAtoms (unqueried : NoQueriedArgument atoms) :
    NormalizedDAG Name graph (Node atoms) where
  requested := requested atoms
  argument := argument atoms
  unique x left right equal := by
    apply Subtype.ext
    funext p edge
    have same := congrArg (decode atoms p) (congrFun (congrFun equal p) edge)
    simpa only [argument, decode_parse] using same
  argumentUnqueried x node p edge child equal := by
    have same := congrArg (decode atoms p) equal
    have input : node.val p edge = .mechanism p child.val :=
      (decode_parse atoms _ _).symm.trans same
    classical
    unfold requested
    split
    · rename_i chosen
      obtain ⟨a, member⟩ := chosen
      exact (unqueried x node p edge child input a member).elim
    · rfl

private theorem feeds_of_subterm (unqueried : NoQueriedArgument atoms) {x y : V}
    (source : Node atoms x) (root : Term Name graph y)
    (present : Appears atoms root) (inside : Subterm root (.mechanism x source.val)) :
    ∃ target : Node atoms y, .mechanism y target.val = root ∧
      Feeds (ofAtoms atoms unqueried) source target := by
  -- Induct on the subterm derivation with the target's occurrence generalized.
  generalize whole : Term.mechanism x source.val = leaf at inside
  induction inside with
  | root term =>
    cases whole
    exact ⟨source, rfl, .self source⟩
  | @argument r _ args p edge child lower ih =>
    let target : Node atoms r := ⟨args, present⟩
    obtain ⟨next, nextEq, feeds⟩ := ih source (appears_argument present p edge) whole
    have input := argument_eq_child atoms target edge next nextEq.symm
    exact ⟨target, rfl, .into edge feeds input⟩

/-- Every retained mechanism node lies below a retained queried root, by its
membership in the subterms of the supplied atom list. -/
theorem every_node_reaches_query_of_coherent (unqueried : NoQueriedArgument atoms)
    (coherence : CoherentRoots atoms) : ReachesQuery (ofAtoms atoms unqueried) := by
  intro x node
  obtain ⟨atom, mem, inside | inside⟩ := node.property
  · have rootAppears : Appears atoms atom.term := ⟨atom, mem, .inl (.root _)⟩
    obtain ⟨root, rootTerm, feeds⟩ := feeds_of_subterm atoms unqueried node atom.term rootAppears inside
    refine ⟨atom.var, root, atom.value, (requested_iff_coherent atoms coherence _ _ _).mpr ?_, feeds⟩
    rcases atom with ⟨y, t, a⟩
    dsimp at rootTerm
    unfold required
    simpa only [rootTerm] using mem
  · cases inside

theorem every_node_reaches_query (unqueried : NoQueriedArgument atoms)
    (consistent : ¬ Inconsistent atoms) : ReachesQuery (ofAtoms atoms unqueried) :=
  every_node_reaches_query_of_coherent atoms unqueried (coherent_of_consistent atoms consistent)

noncomputable def renameTerm (unqueried : NoQueriedArgument atoms) :
    {x : V} → Term Name graph x → Term (Alphabet (ofAtoms atoms unqueried)) graph x
  | _, .constant x a => .constant x (named (ofAtoms atoms unqueried) a)
  | _, .mechanism x args => .mechanism x (fun p edge => renameTerm unqueried (args p edge))

noncomputable def renameAtom (unqueried : NoQueriedArgument atoms) (atom : TermAtom Name graph) :
    TermAtom (Alphabet (ofAtoms atoms unqueried)) graph :=
  ⟨atom.var, renameTerm atoms unqueried atom.term, named (ofAtoms atoms unqueried) atom.value⟩

/-- Expanding a shared node recovers the same structural term with the
original names embedded in the fresh alphabet. -/
theorem node_term_eq (unqueried : NoQueriedArgument atoms) (x : V) (node : Node atoms x) :
    term (ofAtoms atoms unqueried) x node =
      renameTerm atoms unqueried (.mechanism x node.val) := by
  refine (InvImage.wf graph.rank Nat.lt_wfRel.wf).induction
    (C := fun y => ∀ n : Node atoms y, term (ofAtoms atoms unqueried) y n =
      renameTerm atoms unqueried (.mechanism y n.val)) x ?_ node
  intro y ih n
  rw [term.eq_def, renameTerm]
  congr 1
  funext p edge
  have present := appears_argument n.property p edge
  generalize childEq : n.val p edge = child at present ⊢
  have argEq : (ofAtoms atoms unqueried).argument y n p edge = parse atoms child present := by
    dsimp only [ofAtoms, argument]
    cases childEq
    rfl
  rw [argEq]
  cases child with
  | constant p a => rfl
  | mechanism p args =>
    exact ih p (graph.parentBefore edge) ⟨args, present⟩

/-- The DAG event is the original normalized conjunction on the enlarged
alphabet. Constant equations have already been discharged by normalization. -/
theorem queried_iff_normalized_atoms_of_coherent (unqueried : NoQueriedArgument atoms)
    (coherence : CoherentRoots atoms)
    (onlyMechanismRoots : ∀ atom ∈ atoms, ∃ args, atom.term = .mechanism atom.var args)
    {State : Type} (model : Model (Alphabet (ofAtoms atoms unqueried)) State graph) (state : State) :
    Queried (ofAtoms atoms unqueried) model state ↔
      termEventHolds model state (atoms.map (renameAtom atoms unqueried)) := by
  constructor
  · intro queried renamed mem
    obtain ⟨atom, member, rfl⟩ := List.mem_map.mp mem
    obtain ⟨args, eq⟩ := onlyMechanismRoots atom member
    have present : Appears atoms (.mechanism atom.var args) := ⟨atom, member, .inl (eq ▸ .root _)⟩
    let node : Node atoms atom.var := ⟨args, present⟩
    have requiredName : required atoms atom.var node atom.value := by
      rcases atom with ⟨x, t, a⟩
      change t = .mechanism x args at eq
      change (⟨x, .mechanism x args, a⟩ : TermAtom Name graph) ∈ atoms
      rw [← eq]
      exact member
    have evaluated := queried atom.var node atom.value
      ((requested_iff_coherent atoms coherence _ _ _).mpr requiredName)
    rw [node_term_eq] at evaluated
    simpa only [renameAtom, eq] using evaluated
  · intro holds x node a requiredName
    have member := (requested_iff_coherent atoms coherence _ _ _).mp requiredName
    have output := holds _ (List.mem_map.mpr ⟨_, member, rfl⟩)
    rw [node_term_eq]
    exact output

theorem queried_iff_normalized_atoms (unqueried : NoQueriedArgument atoms)
    (consistent : ¬ Inconsistent atoms)
    (onlyMechanismRoots : ∀ atom ∈ atoms, ∃ args, atom.term = .mechanism atom.var args)
    {State : Type} (model : Model (Alphabet (ofAtoms atoms unqueried)) State graph) (state : State) :
    Queried (ofAtoms atoms unqueried) model state ↔
      termEventHolds model state (atoms.map (renameAtom atoms unqueried)) :=
  queried_iff_normalized_atoms_of_coherent atoms unqueried (coherent_of_consistent atoms consistent)
    onlyMechanismRoots model state

/-- The node carrier is finite even when the underlying syntactic term type
is infinite. -/
theorem nodes_finite (variables : List V) (all : ∀ x, x ∈ variables) (x : V) :
    ∃ nodes : List (Node atoms x), ∀ node, node ∈ nodes := by
  obtain ⟨terms, complete⟩ := finite_carrier atoms variables all x
  let asNode (term : Carrier atoms x) : Option (Node atoms x) :=
    match term with
    | ⟨.constant _ _, _⟩ => none
    | ⟨.mechanism _ args, occurs⟩ => some ⟨args, occurs⟩
  refine ⟨terms.filterMap asNode, ?_⟩
  intro node
  let carrier : Carrier atoms x := ⟨.mechanism x node.val, node.property⟩
  exact List.mem_filterMap.mpr ⟨carrier, complete carrier, rfl⟩

#print axioms every_node_reaches_query
#print axioms queried_iff_normalized_atoms
#print axioms nodes_finite

end CtfLean.NormalizedAtomDAG
