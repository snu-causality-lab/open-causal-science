import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ExecutableCongruence
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CongruenceCompleteness

/-!
# Constructing the finite subterm table

The input is a list of typed event atoms and a complete finite list of
parent slots for each variable. Structural equality uses decidable equality
of variable and value names and scans exactly those parent slots.
-/

namespace CtfLean.ExecutableCongruence

open WorldTerms Congruence

universe u v

variable {Var : Type u} {Value : Var → Type v} {graph : Graph Var}

private def termEq [∀ x, DecidableEq (Value x)] (parents : Parents graph) :
    {x : Var} → Term Value graph x → Term Value graph x → Bool
  | _, .constant _ a, .constant _ b => decide (a = b)
  | _, .constant _ _, .mechanism _ _ => false
  | _, .mechanism _ _, .constant _ _ => false
  | _, .mechanism x left, .mechanism _ right =>
    (parents x).all fun slot =>
      termEq parents (left slot.val slot.property) (right slot.val slot.property)
termination_by structural _ left _ => left

private theorem termEq_iff [∀ x, DecidableEq (Value x)] (parents : Parents graph)
    (complete : ∀ (x p : Var) (edge : graph.parent p x), ⟨p, edge⟩ ∈ parents x)
    {x : Var} (a b : Term Value graph x) :
    termEq parents a b = true ↔ a = b := by
  induction a with
  | constant x a =>
    cases b <;> simp [termEq]
  | mechanism x left ih =>
    cases b with
    | constant x b => simp [termEq]
    | mechanism x right =>
      simp only [termEq, List.all_eq_true]
      constructor
      · intro each
        have same : left = right := by
          funext p edge
          exact (ih p edge _).mp (each ⟨p, edge⟩ (complete x p edge))
        rw [same]
      · intro equal slot _
        cases equal
        exact (ih slot.val slot.property _).mpr rfl

private def keyEq [DecidableEq Var] [∀ x, DecidableEq (Value x)] (parents : Parents graph)
    (left right : TermKey Value graph) : Bool :=
  if equal : right.fst = left.fst then termEq parents left.snd (equal ▸ right.snd) else false

private theorem keyEq_iff [DecidableEq Var] [∀ x, DecidableEq (Value x)]
    (parents : Parents graph)
    (complete : ∀ (x p : Var) (edge : graph.parent p x), ⟨p, edge⟩ ∈ parents x)
    (left right : TermKey Value graph) :
    keyEq parents left right = true ↔ left = right := by
  rcases left with ⟨x, a⟩
  rcases right with ⟨y, b⟩
  by_cases equal : y = x
  · subst y
    constructor
    · intro checked
      have termEqual := (termEq_iff parents complete a b).mp (by simpa [keyEq] using checked)
      rw [termEqual]
    · intro equal
      cases equal
      simp [keyEq, (termEq_iff parents complete a a).mpr rfl]
  · constructor
    · simp [keyEq, equal]
    · intro same
      exact (equal (congrArg Sigma.fst same.symm)).elim

/-- Decidable structural equality of typed term keys. -/
def keyDecidableEq [DecidableEq Var] [∀ x, DecidableEq (Value x)]
    (parents : Parents graph)
    (complete : ∀ (x p : Var) (edge : graph.parent p x), ⟨p, edge⟩ ∈ parents x) :
    DecidableEq (TermKey Value graph) :=
  fun a b => decidable_of_iff (keyEq parents a b = true) (keyEq_iff parents complete a b)

private def subterms (parents : Parents graph) :
    {x : Var} → Term Value graph x → List (TermKey Value graph)
  | _, .constant x a => [⟨x, .constant x a⟩]
  | _, .mechanism x args =>
    ⟨x, .mechanism x args⟩ :: (parents x).flatMap fun slot =>
      subterms parents (args slot.val slot.property)

private theorem mem_subterms [DecidableEq Var] (parents : Parents graph)
    (complete : ∀ (x p : Var) (edge : graph.parent p x), ⟨p, edge⟩ ∈ parents x)
    {r x : Var} (root : Term Value graph r) (term : Term Value graph x) :
    (⟨x, term⟩ : TermKey Value graph) ∈ subterms parents root ↔ Subterm root term := by
  constructor
  · intro member
    induction root with
    | constant r a =>
      rw [subterms, List.mem_singleton] at member
      cases member
      exact .root _
    | mechanism r args ih =>
      rw [subterms, List.mem_cons] at member
      rcases member with equal | lower
      · cases equal
        exact .root _
      · obtain ⟨slot, _, below⟩ := List.mem_flatMap.mp lower
        exact .argument slot.val slot.property (ih slot.val slot.property below)
  · intro occurs
    induction occurs with
    | root root =>
      cases root <;> simp [subterms]
    | argument p edge _ ih =>
      rw [subterms]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨⟨p, edge⟩, complete _ p edge, ih⟩)

/-- Keep one occurrence of each entry, preserving the order of the retained entries. -/
def deduplicate [DecidableEq α] : List α → List α
  | [] => []
  | a :: rest => if a ∈ rest then deduplicate rest else a :: deduplicate rest

theorem mem_deduplicate [DecidableEq α] {a : α} (items : List α) :
    a ∈ deduplicate items ↔ a ∈ items := by
  induction items with
  | nil => rfl
  | cons b rest ih =>
    unfold deduplicate
    split
    · rename_i member
      rw [ih, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun equal => equal ▸ member) id⟩
    · simp [ih]

theorem deduplicate_nodup [DecidableEq α] (items : List α) :
    (deduplicate items).Nodup := by
  induction items with
  | nil => exact List.nodup_nil
  | cons b rest ih =>
    unfold deduplicate
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨fun h => ‹b ∉ rest› ((mem_deduplicate _).mp h), ih⟩

private def rawKeys (parents : Parents graph) (atoms : List (TermAtom Value graph)) :
    List (TermKey Value graph) :=
  atoms.flatMap fun atom =>
    subterms parents atom.term ++ subterms parents (.constant atom.var atom.value)

variable [DecidableEq Var] [∀ x, DecidableEq (Value x)]
variable (parents : Parents graph)
variable (complete : ∀ (x p : Var) (edge : graph.parent p x), ⟨p, edge⟩ ∈ parents x)
variable (atoms : List (TermAtom Value graph))

/-- Enumerate the event's typed term keys with no duplicates. -/
def eventKeys : List (TermKey Value graph) :=
  letI := keyDecidableEq (Value := Value) parents complete
  deduplicate (rawKeys parents atoms)

theorem mem_eventKeys {x : Var} (term : Term Value graph x) :
    (⟨x, term⟩ : TermKey Value graph) ∈ eventKeys parents complete atoms ↔ Appears atoms term := by
  letI := keyDecidableEq (Value := Value) parents complete
  simp only [eventKeys, mem_deduplicate, rawKeys, List.mem_flatMap, List.mem_append,
    mem_subterms parents complete, Appears]

private theorem eventKeys_nodup : (eventKeys parents complete atoms).Nodup :=
  @deduplicate_nodup _ (keyDecidableEq parents complete) _

/-- Find the index for a term key known to occur in the input event. -/
def eventIndex (key : TermKey Value graph) (member : key ∈ eventKeys parents complete atoms) :
    Fin (eventKeys parents complete atoms).length :=
  letI := keyDecidableEq (Value := Value) parents complete
  ⟨(eventKeys parents complete atoms).idxOf key, List.idxOf_lt_length_of_mem member⟩

theorem get_eventIndex (key : TermKey Value graph)
    (member : key ∈ eventKeys parents complete atoms) :
    (eventKeys parents complete atoms)[eventIndex parents complete atoms key member] = key := by
  letI := keyDecidableEq (Value := Value) parents complete
  exact List.getElem_idxOf (List.idxOf_lt_length_of_mem member)

private theorem getKey_injective :
    Function.Injective (fun i : Fin (eventKeys parents complete atoms).length =>
      (eventKeys parents complete atoms)[i]) := by
  letI := keyDecidableEq (Value := Value) parents complete
  intro i j same
  apply Fin.ext
  rw [← (eventKeys_nodup parents complete atoms).idxOf_getElem i.val i.isLt,
    ← (eventKeys_nodup parents complete atoms).idxOf_getElem j.val j.isLt]
  exact congrArg ((eventKeys parents complete atoms).idxOf ·) same

/-- Find a term key in the event's finite table, or return none. -/
def findEventIndex (key : TermKey Value graph) : Option (Fin (eventKeys parents complete atoms).length) :=
  letI := keyDecidableEq (Value := Value) parents complete
  (eventKeys parents complete atoms).finIdxOf? key

theorem findEventIndex_iff {key : TermKey Value graph}
    {i : Fin (eventKeys parents complete atoms).length} :
    findEventIndex parents complete atoms key = some i ↔
      (eventKeys parents complete atoms)[i] = key := by
  letI := keyDecidableEq (Value := Value) parents complete
  unfold findEventIndex
  rw [List.finIdxOf?_eq_some_iff]
  constructor
  · exact And.left
  · intro equal
    refine ⟨equal, fun j smaller eq => ?_⟩
    have same := getKey_injective parents complete atoms (eq.trans equal.symm)
    exact (Fin.ne_of_lt smaller) same

private theorem child_mem_eventKeys {x : Var}
    (args : (p : Var) → graph.parent p x → Term Value graph p)
    (parentMember : (⟨x, .mechanism x args⟩ : TermKey Value graph) ∈
      eventKeys parents complete atoms) (p : Var) (edge : graph.parent p x) :
    (⟨p, args p edge⟩ : TermKey Value graph) ∈ eventKeys parents complete atoms :=
  (mem_eventKeys parents complete atoms _).mpr
    (QuotientModel.appears_argument ((mem_eventKeys parents complete atoms _).mp parentMember) p edge)

private def childIndices :
    (key : TermKey Value graph) → key ∈ eventKeys parents complete atoms →
      Option (List (Fin (eventKeys parents complete atoms).length))
  | ⟨_, .constant _ _⟩, _ => none
  | ⟨x, .mechanism _ args⟩, member =>
    some ((parents x).map fun slot =>
      eventIndex parents complete atoms ⟨slot.val, args slot.val slot.property⟩
        (child_mem_eventKeys parents complete atoms args member slot.val slot.property))

private theorem childIndices_correct (key : TermKey Value graph)
    (member : key ∈ eventKeys parents complete atoms) :
    (childIndices parents complete atoms key member).map
        (List.map fun i => (eventKeys parents complete atoms)[i]) =
      argumentKeys parents key := by
  rcases key with ⟨x, t⟩
  cases t with
  | constant => rfl
  | mechanism x args =>
    simp only [childIndices, argumentKeys, Option.map_some, Option.some.injEq, List.map_map]
    exact List.map_congr_left (fun slot _ => get_eventIndex parents complete atoms _ _)

private def atomIndices (atom : {a // a ∈ atoms}) :
    Pair (eventKeys parents complete atoms).length :=
  let leftKey : TermKey Value graph := ⟨atom.val.var, atom.val.term⟩
  let rightKey : TermKey Value graph := ⟨atom.val.var, .constant atom.val.var atom.val.value⟩
  (eventIndex parents complete atoms leftKey
      ((mem_eventKeys parents complete atoms _).mpr
        ⟨atom.val, atom.property, .inl (.root _)⟩),
    eventIndex parents complete atoms rightKey
      ((mem_eventKeys parents complete atoms _).mpr
        ⟨atom.val, atom.property, .inr (.root _)⟩))

private theorem atomIndices_correct (atom : {a // a ∈ atoms}) :
    (eventKeys parents complete atoms)[(atomIndices parents complete atoms atom).1] =
      ⟨atom.val.var, atom.val.term⟩ ∧
    (eventKeys parents complete atoms)[(atomIndices parents complete atoms atom).2] =
      ⟨atom.val.var, .constant atom.val.var atom.val.value⟩ :=
  ⟨get_eventIndex parents complete atoms _
    ((mem_eventKeys parents complete atoms _).mpr ⟨atom.val, atom.property, .inl (.root _)⟩),
    get_eventIndex parents complete atoms _
      ((mem_eventKeys parents complete atoms _).mpr ⟨atom.val, atom.property, .inr (.root _)⟩)⟩

/-- Construct the indexed subterm table and the atom equations from the event. -/
def ofAtoms : TermTable (eventKeys parents complete atoms).length atoms where
  key i := (eventKeys parents complete atoms)[i]
  keyInjective := getKey_injective parents complete atoms
  covers term := by
    rw [← mem_eventKeys parents complete atoms term, List.mem_iff_getElem]
    constructor
    · rintro ⟨i, inBounds, eq⟩
      exact ⟨⟨i, inBounds⟩, eq⟩
    · rintro ⟨i, eq⟩
      exact ⟨i.val, i.isLt, eq⟩
  parents := parents
  parentsComplete := complete
  children i := childIndices parents complete atoms (eventKeys parents complete atoms)[i]
    (List.getElem_mem i.isLt)
  childrenCorrect i := childIndices_correct parents complete atoms _ (List.getElem_mem i.isLt)
  equations := atoms.attach.map (atomIndices parents complete atoms)
  equationsCorrect i j := by
    rw [List.mem_map]
    constructor
    · rintro ⟨atom, _, eq⟩
      have correct := atomIndices_correct parents complete atoms atom
      have leftEq := congrArg (fun k : Fin (eventKeys parents complete atoms).length =>
        (eventKeys parents complete atoms)[k]) (congrArg Prod.fst eq)
      have rightEq := congrArg (fun k : Fin (eventKeys parents complete atoms).length =>
        (eventKeys parents complete atoms)[k]) (congrArg Prod.snd eq)
      exact ⟨atom.val, atom.property, leftEq.symm.trans correct.1, rightEq.symm.trans correct.2⟩
    · rintro ⟨atom, member, left, right⟩
      let entry : {a // a ∈ atoms} := ⟨atom, member⟩
      have correct := atomIndices_correct parents complete atoms entry
      refine ⟨entry, List.mem_attach atoms entry, Prod.ext ?_ ?_⟩
      · exact getKey_injective parents complete atoms (correct.1.trans left.symm)
      · exact getKey_injective parents complete atoms (correct.2.trans right.symm)

#print axioms mem_eventKeys
#print axioms ofAtoms

end CtfLean.ExecutableCongruence

/-! The two-predecessor family measures the actual pre-deduplication
 traversal used by the term-table constructor. -/
namespace CtfLean.ExecutableCongruence

open WorldTerms

namespace FibonacciTraversal

def graph (n : Nat) : Graph (Fin n) where
  parent p x := p.val + 1 = x.val ∨ p.val + 2 = x.val
  rank x := x.val
  parentBefore := by
    intro p x edge
    change p.val + 1 = x.val ∨ p.val + 2 = x.val at edge
    omega

private def parents {n : Nat} (x : Fin n) : List {p : Fin n // (graph n).parent p x} := by
  have bound := x.isLt
  match h : x.val with
  | 0 => exact []
  | 1 => exact [⟨⟨0, by omega⟩, .inl h.symm⟩]
  | j + 2 =>
    exact [⟨⟨j + 1, by omega⟩, .inl h.symm⟩, ⟨⟨j, by omega⟩, .inr h.symm⟩]

private theorem parents_complete {n : Nat} (x p : Fin n) (edge : (graph n).parent p x) :
    ⟨p, edge⟩ ∈ parents x := by
  rcases x with ⟨idx, less⟩
  rcases p with ⟨p, hp⟩
  change p + 1 = idx ∨ p + 2 = idx at edge
  cases idx with
  | zero => omega
  | succ idx =>
    cases idx with
    | zero =>
      have atZero : p = 0 := by omega
      simp [parents, atZero]
    | succ j =>
      rcases edge with previous | earlier
      · have atPrevious : p = j + 1 := by omega
        simp [parents, atPrevious]
      · have atEarlier : p = j := by omega
        simp [parents, atEarlier]

/-- The same query's indexed graph has at most two argument arcs per node. -/
theorem indexed_argument_arcs_le (n : Nat) :
    ((List.finRange n).map (fun x => (parents x).length)).sum ≤ 2 * n := by
  have boundList (xs : List (Fin n)) : (xs.map (fun x => (parents x).length)).sum ≤ 2 * xs.length := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons x xs ih =>
      have atMost : (parents x).length ≤ 2 := by
        unfold parents
        split <;> simp only [List.length_cons, List.length_nil] <;> omega
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  simpa only [List.length_finRange] using boundList (List.finRange n)

def term {n : Nat} (x : Fin n) : Term (fun _ => Bool) (graph n) x :=
  .mechanism x fun p _ => term p
termination_by x.val
decreasing_by exact (graph n).parentBefore ‹(graph n).parent _ _›

/-- Length of the existing raw subterm list, before structural deduplication. -/
def visits {n : Nat} (x : Fin n) : Nat := (subterms parents (term x)).length

private theorem visits_zero {n : Nat} (inside : 0 < n) : visits (⟨0, inside⟩ : Fin n) = 1 := by
  unfold visits
  rw [term, subterms]
  simp [parents]

private theorem visits_one {n : Nat} (inside : 1 < n) :
    visits (⟨1, inside⟩ : Fin n) = 1 + visits (⟨0, by omega⟩ : Fin n) := by
  unfold visits
  rw [term, subterms]
  simp [parents, Nat.add_comm]

private theorem visits_two {n : Nat} (j : Nat) (inside : j + 2 < n) :
    visits (⟨j+2, inside⟩ : Fin n) =
      1 + visits (⟨j+1, by omega⟩ : Fin n) + visits (⟨j, by omega⟩ : Fin n) := by
  unfold visits
  rw [term, subterms]
  simp [parents, List.length_append, Nat.add_comm, Nat.add_assoc]

private theorem visits_nondecreasing {n : Nat} (j : Nat) (inside : j + 1 < n) :
    visits (⟨j, by omega⟩ : Fin n) ≤ visits (⟨j + 1, inside⟩ : Fin n) := by
  cases j with
  | zero => rw [visits_one]; omega
  | succ j => rw [visits_two]; omega

/-- At a query of rank `2 * k`, the checked tree traversal lists at least
`2 ^ k` occurrences even though the family uses only one mechanism per vertex. -/
theorem visits_exponential {n : Nat} (k : Nat) (inside : 2 * k < n) :
    2 ^ k ≤ visits (⟨2 * k, inside⟩ : Fin n) := by
  induction k with
  | zero => rw [visits_zero]; exact Nat.le_refl _
  | succ k ih =>
    have previous := ih (by omega)
    have mono := visits_nondecreasing (n := n) (2 * k) (by omega)
    have rankEq : (⟨2 * (k + 1), inside⟩ : Fin n) = ⟨2 * k + 2, by omega⟩ :=
      Fin.eq_of_val_eq (by change 2 * (k + 1) = 2 * k + 2; omega)
    rw [rankEq, visits_two, Nat.pow_succ]
    omega

/-- The actual single-equation input adds one name occurrence to the same list. -/
theorem raw_query_exponential {n : Nat} (k : Nat) (inside : 2 * k < n) :
    let x : Fin n := ⟨2*k, inside⟩
    2 ^ k ≤ (rawKeys parents ([⟨x, term x, false⟩] : List (TermAtom (fun _ => Bool) (graph n)))).length := by
  dsimp only
  simp only [rawKeys, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
  exact Nat.le_trans (visits_exponential k inside) (Nat.le_add_right _ _)

#print axioms indexed_argument_arcs_le
#print axioms visits_exponential
#print axioms raw_query_exponential

end FibonacciTraversal
end CtfLean.ExecutableCongruence
