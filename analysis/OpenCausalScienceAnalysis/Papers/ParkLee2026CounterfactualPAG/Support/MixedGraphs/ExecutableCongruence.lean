import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.Congruence

/-!
# Executable ground congruence on finite subterm tables

A Boolean matrix records ordered pairs of related subterm indices. Each
pass adds symmetry, transitivity and congruence consequences of the previous
matrix. The loop stops at a fixed point. Its termination measure counts
unrelated ordered pairs.
-/

namespace CtfLean.ExecutableCongruence

abbrev Pair (n : Nat) := Fin n × Fin n

/-- Each ordered pair of applications with the same symbol has one row of
corresponding argument pairs. Other ordered pairs have no congruence rule. -/
structure Rules (n : Nat) where
  equations : List (Pair n)
  arguments : Fin n → Fin n → Option (List (Pair n))

inductive Related {n : Nat} (rules : Rules n) : Fin n → Fin n → Prop where
  | assumption {i j} (member : (i, j) ∈ rules.equations) : Related rules i j
  | refl (i) : Related rules i i
  | symm {i j} : Related rules i j → Related rules j i
  | trans {i j k} : Related rules i j → Related rules j k → Related rules i k
  | congr {i j pairs} (row : rules.arguments i j = some pairs)
      (each : ∀ pair ∈ pairs, Related rules pair.1 pair.2) : Related rules i j

abbrev Matrix (n : Nat) := Vector (Vector Bool n) n

def Matrix.read {n : Nat} (matrix : Matrix n) (i j : Fin n) : Bool :=
  (matrix[i.val]'i.isLt)[j.val]'j.isLt

private def Matrix.ofFn {n : Nat} (entries : Fin n → Fin n → Bool) : Matrix n :=
  Vector.ofFn fun i => Vector.ofFn (entries i)

@[simp] private theorem Matrix.read_ofFn {n : Nat} (entries : Fin n → Fin n → Bool)
    (i j : Fin n) : (Matrix.ofFn entries).read i j = entries i j := by
  simp [Matrix.read, Matrix.ofFn]

private theorem Matrix.ext {n : Nat} {left right : Matrix n}
    (same : ∀ i j, left.read i j = right.read i j) : left = right := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  exact same ⟨i, hi⟩ ⟨j, hj⟩

private def pairs (n : Nat) : List (Pair n) :=
  (List.finRange n).flatMap fun i => (List.finRange n).map fun j => (i, j)

private theorem mem_pairs {n : Nat} (pair : Pair n) : pair ∈ pairs n := by
  exact List.mem_flatMap.mpr ⟨pair.1, List.mem_finRange _, List.mem_map.mpr
    ⟨pair.2, List.mem_finRange _, rfl⟩⟩

private def initial {n : Nat} (rules : Rules n) : Matrix n :=
  Matrix.ofFn fun i j => i == j || rules.equations.contains (i, j)

private def argumentsRelated {n : Nat} (matrix : Matrix n) (row : Option (List (Pair n))) :
    Bool :=
  match row with
  | none => false
  | some arguments => arguments.all fun pair => matrix.read pair.1 pair.2

private theorem argumentsRelated_iff {n : Nat} {matrix : Matrix n}
    {row : Option (List (Pair n))} :
    argumentsRelated matrix row = true ↔
      ∃ arguments, row = some arguments ∧
        ∀ pair ∈ arguments, matrix.read pair.1 pair.2 = true := by
  cases row <;> simp [argumentsRelated, List.all_eq_true]

private def step {n : Nat} (rules : Rules n) (matrix : Matrix n) : Matrix n :=
  Matrix.ofFn fun i j =>
    matrix.read i j || matrix.read j i ||
      (List.finRange n).any (fun k => matrix.read i k && matrix.read k j) ||
      argumentsRelated matrix (rules.arguments i j)

private theorem step_iff {n : Nat} {rules : Rules n} {matrix : Matrix n} {i j : Fin n} :
    (step rules matrix).read i j = true ↔
      ((matrix.read i j = true ∨ matrix.read j i = true) ∨
        (∃ k, matrix.read i k = true ∧ matrix.read k j = true)) ∨
      (∃ arguments, rules.arguments i j = some arguments ∧
        ∀ pair ∈ arguments, matrix.read pair.1 pair.2 = true) := by
  simp [step, List.any_eq_true, List.mem_finRange, argumentsRelated_iff]

private theorem step_extends {n : Nat} {rules : Rules n} {matrix : Matrix n} {i j : Fin n}
    (present : matrix.read i j = true) : (step rules matrix).read i j = true :=
  step_iff.mpr (.inl (.inl (.inl present)))

private def missing {n : Nat} (matrix : Matrix n) : List (Pair n) :=
  (pairs n).filter fun pair => !matrix.read pair.1 pair.2

private theorem step_decreases {n : Nat} {rules : Rules n} {matrix : Matrix n}
    (changed : step rules matrix ≠ matrix) :
    (missing (step rules matrix)).length < (missing matrix).length := by
  have filterEq : (missing matrix).filter
      (fun pair => !(step rules matrix).read pair.1 pair.2) =
      missing (step rules matrix) := by
    unfold missing
    rw [List.filter_filter]
    apply List.filter_congr
    intro pair _
    cases h : (step rules matrix).read pair.1 pair.2
    · have prior : matrix.read pair.1 pair.2 = false := by
        apply Bool.eq_false_iff.mpr
        intro prior
        have := step_extends (rules := rules) prior
        simp [h] at this
      simp [prior]
    · simp
  have subset : (missing (step rules matrix)).Sublist (missing matrix) := by
    rw [← filterEq]
    exact List.filter_sublist
  apply Nat.lt_of_le_of_ne subset.length_le
  intro lengths
  have sameMissing := subset.eq_of_length lengths
  apply changed
  apply Matrix.ext
  intro i j
  apply Bool.eq_iff_iff.mpr
  refine ⟨?_, step_extends⟩
  intro newEntry
  apply (Bool.not_eq_false _).mp
  intro oldEntry
  have absent : (i, j) ∈ missing matrix :=
    List.mem_filter.mpr ⟨mem_pairs _, by simp [oldEntry]⟩
  rw [← sameMissing] at absent
  have := (List.mem_filter.mp absent).2
  simp [newEntry] at this

private def saturate {n : Nat} (rules : Rules n) (matrix : Matrix n) : Matrix n :=
  let next := step rules matrix
  if next = matrix then matrix else saturate rules next
termination_by (missing matrix).length
decreasing_by exact step_decreases ‹step rules matrix ≠ matrix›

/-- Compute ground congruence by saturating the finite matrix of term pairs. -/
def closure {n : Nat} (rules : Rules n) : Matrix n :=
  saturate rules (initial rules)

private theorem saturate_spec {n : Nat} (rules : Rules n) (matrix : Matrix n)
    (sound : ∀ i j, matrix.read i j = true → Related rules i j) :
    let final := saturate rules matrix
    step rules final = final ∧
      (∀ i j, matrix.read i j = true → final.read i j = true) ∧
      (∀ i j, final.read i j = true → Related rules i j) := by
  rw [saturate]
  split
  · rename_i stable
    exact ⟨stable, fun _ _ present => present, sound⟩
  · rename_i changed
    have nextSound : ∀ i j, (step rules matrix).read i j = true → Related rules i j := by
      intro i j present
      rcases step_iff.mp present with ((same | reverse) | ⟨k, left, right⟩) |
          ⟨arguments, row, each⟩
      · exact sound i j same
      · exact .symm (sound j i reverse)
      · exact .trans (sound i k left) (sound k j right)
      · exact .congr row (fun pair member => sound _ _ (each pair member))
    obtain ⟨stable, preserves, finalSound⟩ := saturate_spec rules (step rules matrix) nextSound
    exact ⟨stable, fun i j present => preserves i j (step_extends present), finalSound⟩
termination_by (missing matrix).length
decreasing_by exact step_decreases ‹step rules matrix ≠ matrix›

private theorem initial_iff {n : Nat} {rules : Rules n} {i j : Fin n} :
    (initial rules).read i j = true ↔ i = j ∨ (i, j) ∈ rules.equations := by
  simp [initial]

/-- The executable matrix contains exactly the finite ground derivations. -/
theorem closure_read_iff {n : Nat} (rules : Rules n) (i j : Fin n) :
    (closure rules).read i j = true ↔ Related rules i j := by
  have initialSound : ∀ a b, (initial rules).read a b = true → Related rules a b := by
    intro a b present
    rcases initial_iff.mp present with equal | assumption
    · cases equal
      exact .refl _
    · exact .assumption assumption
  obtain ⟨stable, preserves, sound⟩ := saturate_spec rules (initial rules) initialSound
  change step rules (closure rules) = closure rules at stable
  refine ⟨sound i j, ?_⟩
  intro related
  induction related with
  | assumption member => exact preserves _ _ (initial_iff.mpr (.inr member))
  | refl => exact preserves _ _ (initial_iff.mpr (.inl rfl))
  | symm _ ih =>
    rw [← stable]
    exact step_iff.mpr (.inl (.inl (.inr ih)))
  | trans _ _ first second =>
    rw [← stable]
    exact step_iff.mpr (.inl (.inr ⟨_, first, second⟩))
  | congr row _ ih =>
    rw [← stable]
    exact step_iff.mpr (.inr ⟨_, row, ih⟩)

open WorldTerms Congruence

universe u v

variable {Var : Type u} {Value : Var → Type v} {graph : Graph Var}

abbrev TermKey (Value : Var → Type v) (graph : Graph Var) :=
  Σ x, Term Value graph x

abbrev Parents (graph : Graph Var) := (x : Var) → List {p : Var // graph.parent p x}

/-- List the typed argument keys of an application in the supplied parent order. -/
def argumentKeys (parents : Parents graph) : TermKey Value graph →
    Option (List (TermKey Value graph))
  | ⟨_, .constant _ _⟩ => none
  | ⟨x, .mechanism _ args⟩ =>
    some ((parents x).map fun slot => ⟨slot.val, args slot.val slot.property⟩)

/-- A supplied subterm DAG, with one index per typed term and its children
listed in the common parent order for that sort. -/
structure TermTable (n : Nat) (atoms : List (TermAtom Value graph)) where
  key : Fin n → TermKey Value graph
  keyInjective : Function.Injective key
  covers : ∀ {x : Var} (term : Term Value graph x),
    Appears atoms term ↔ ∃ i, key i = ⟨x, term⟩
  parents : Parents graph
  parentsComplete : ∀ (x p : Var) (edge : graph.parent p x), ⟨p, edge⟩ ∈ parents x
  children : Fin n → Option (List (Fin n))
  childrenCorrect : ∀ i, (children i).map (List.map key) = argumentKeys parents (key i)
  equations : List (Pair n)
  equationsCorrect : ∀ i j, (i, j) ∈ equations ↔
    ∃ atom ∈ atoms, key i = ⟨atom.var, atom.term⟩ ∧
      key j = ⟨atom.var, .constant atom.var atom.value⟩

/-- Enumerate the candidate congruence rules by comparing application sorts and
pairing the corresponding child indices. -/
def TermTable.rules [DecidableEq Var] {n : Nat} {atoms : List (TermAtom Value graph)}
    (table : TermTable n atoms) : Rules n where
  equations := table.equations
  arguments i j :=
    if (table.key i).1 = (table.key j).1 then
      (table.children i).bind fun left => (table.children j).map (List.zip left)
    else none

private theorem TermTable.children_of_application {n : Nat}
    {atoms : List (TermAtom Value graph)} (table : TermTable n atoms) {i : Fin n}
    {x : Var} {args : (p : Var) → graph.parent p x → Term Value graph p}
    (application : table.key i = ⟨x, .mechanism x args⟩) :
    ∃ children, table.children i = some children ∧
      children.map table.key = (table.parents x).map (fun slot => ⟨slot.val, args slot.val slot.property⟩) := by
  have correct := table.childrenCorrect i
  rw [application] at correct
  cases childEq : table.children i with
  | none => simp [childEq, argumentKeys] at correct
  | some childList =>
    exact ⟨childList, rfl, Option.some.inj (by simpa [childEq, argumentKeys] using correct)⟩

private theorem TermTable.application_of_children {n : Nat} {atoms : List (TermAtom Value graph)}
    (table : TermTable n atoms) {i : Fin n} {children : List (Fin n)}
    (childEq : table.children i = some children) :
    ∃ (x : Var) (args : (p : Var) → graph.parent p x → Term Value graph p),
      table.key i = ⟨x, .mechanism x args⟩ := by
  have correct := table.childrenCorrect i
  rw [childEq] at correct
  rcases keyEq : table.key i with ⟨x, term⟩
  cases term with
  | constant x value => simp [keyEq, argumentKeys] at correct
  | mechanism x args => exact ⟨x, args, rfl⟩

theorem TermTable.rule_of_applications [DecidableEq Var] {n : Nat}
    {atoms : List (TermAtom Value graph)} (table : TermTable n atoms) {i j : Fin n}
    {x : Var} {left right : (p : Var) → graph.parent p x → Term Value graph p}
    (leftKey : table.key i = ⟨x, .mechanism x left⟩)
    (rightKey : table.key j = ⟨x, .mechanism x right⟩) :
    ∃ row, table.rules.arguments i j = some row ∧
      row.map (fun pair => (table.key pair.1, table.key pair.2)) =
        (table.parents x).map fun slot =>
          (⟨slot.val, left slot.val slot.property⟩, ⟨slot.val, right slot.val slot.property⟩) := by
  obtain ⟨as, childrenI, namesI⟩ := table.children_of_application leftKey
  obtain ⟨bs, childrenJ, namesJ⟩ := table.children_of_application rightKey
  refine ⟨as.zip bs, by simp [rules, leftKey, rightKey, childrenI, childrenJ], ?_⟩
  change (as.zip bs).map (Prod.map table.key table.key) = _
  rw [← List.zip_map, namesI, namesJ, List.zip_map']

theorem TermTable.applications_of_rule [DecidableEq Var] {n : Nat}
    {atoms : List (TermAtom Value graph)} (table : TermTable n atoms)
    {i j : Fin n} {row : List (Pair n)} (hasRule : table.rules.arguments i j = some row) :
    ∃ (x : Var) (left right : (p : Var) → graph.parent p x → Term Value graph p),
      table.key i = ⟨x, .mechanism x left⟩ ∧ table.key j = ⟨x, .mechanism x right⟩ := by
  unfold rules at hasRule
  simp only at hasRule
  split at hasRule
  · rename_i sameSort
    cases leftEq : table.children i with
    | none => simp [leftEq] at hasRule
    | some as =>
      cases rightEq : table.children j with
      | none => simp [leftEq, rightEq] at hasRule
      | some bs =>
        obtain ⟨x, left, leftKey⟩ := table.application_of_children leftEq
        obtain ⟨y, right, rightKey⟩ := table.application_of_children rightEq
        rw [leftKey, rightKey] at sameSort
        change x = y at sameSort
        subst y
        exact ⟨x, left, right, leftKey, rightKey⟩
  · contradiction

private def KeyDerives (atoms : List (TermAtom Value graph)) (left right : TermKey Value graph) :
    Prop :=
  ∃ (x : Var) (a b : Term Value graph x),
    left = ⟨x, a⟩ ∧ right = ⟨x, b⟩ ∧ Derives atoms a b

private theorem keyDerives_iff {atoms : List (TermAtom Value graph)} {x : Var}
    {a b : Term Value graph x} :
    KeyDerives atoms ⟨x, a⟩ ⟨x, b⟩ ↔ Derives atoms a b := by
  constructor
  · rintro ⟨y, c, d, left, right, derives⟩
    cases left
    cases right
    exact derives
  · intro derives
    exact ⟨x, a, b, rfl, rfl, derives⟩

private theorem TermTable.sound [DecidableEq Var] {n : Nat} {atoms : List (TermAtom Value graph)}
    (table : TermTable n atoms) {i j : Fin n} (related : Related table.rules i j) :
    KeyDerives atoms (table.key i) (table.key j) := by
  induction related with
  | assumption member =>
    obtain ⟨atom, appears, left, right⟩ := (table.equationsCorrect _ _).mp member
    exact ⟨atom.var, atom.term, .constant _ _, left, right, .hypothesis atom appears⟩
  | refl i =>
    rcases eq : table.key i with ⟨x, term⟩
    exact keyDerives_iff.mpr (.refl ((table.covers term).mpr ⟨i, eq⟩))
  | symm _ ih =>
    obtain ⟨x, a, b, left, right, proof⟩ := ih
    exact ⟨x, b, a, right, left, .symm proof⟩
  | trans _ _ first second =>
    obtain ⟨x, a, b, left, mid, firstDerives⟩ := first
    obtain ⟨y, c, d, mid', right, secondDerives⟩ := second
    have eq := mid.symm.trans mid'
    cases eq
    exact ⟨x, a, d, left, right, .trans firstDerives secondDerives⟩
  | congr row _ ih =>
    obtain ⟨x, left, right, leftKey, rightKey⟩ := table.applications_of_rule row
    obtain ⟨row', same, entries⟩ := table.rule_of_applications leftKey rightKey
    have equal := Option.some.inj (same.symm.trans row)
    subst row'
    refine ⟨x, .mechanism x left, .mechanism x right, leftKey, rightKey, .congr
      ((table.covers _).mpr ⟨_, leftKey⟩) ((table.covers _).mpr ⟨_, rightKey⟩) ?_⟩
    intro p edge
    have member : ((⟨p, left p edge⟩, ⟨p, right p edge⟩) :
        TermKey Value graph × TermKey Value graph) ∈ (table.parents x).map
          (fun slot => (⟨slot.val, left slot.val slot.property⟩,
            ⟨slot.val, right slot.val slot.property⟩)) :=
      List.mem_map.mpr ⟨⟨p, edge⟩, table.parentsComplete x p edge, rfl⟩
    rw [← entries] at member
    obtain ⟨pair, mem, keyEq⟩ := List.mem_map.mp member
    have proof := ih pair mem
    have leftEq : table.key pair.1 = ⟨p, left p edge⟩ := congrArg Prod.fst keyEq
    have rightEq : table.key pair.2 = ⟨p, right p edge⟩ := congrArg Prod.snd keyEq
    rw [leftEq, rightEq] at proof
    exact keyDerives_iff.mp proof

private theorem TermTable.complete [DecidableEq Var] {n : Nat}
    {atoms : List (TermAtom Value graph)} (table : TermTable n atoms) {x : Var}
    {a b : Term Value graph x} (derives : Derives atoms a b) :
    ∀ i j, table.key i = ⟨x, a⟩ → table.key j = ⟨x, b⟩ → Related table.rules i j := by
  induction derives with
  | hypothesis atom member =>
    intro i j left right
    exact .assumption ((table.equationsCorrect i j).mpr ⟨atom, member, left, right⟩)
  | refl _ =>
    intro i j left right
    have equal := table.keyInjective (left.trans right.symm)
    cases equal
    exact .refl _
  | symm _ ih =>
    exact fun i j left right => .symm (ih j i right left)
  | trans first _ ihFirst ihSecond =>
    intro i j left right
    obtain ⟨k, middle⟩ := (table.covers _).mp (derives_appears first).2
    exact .trans (ihFirst i k left middle) (ihSecond k j middle right)
  | @congr x left right _ _ _ ih =>
    intro i j leftKey rightKey
    obtain ⟨row, hasRule, entries⟩ := table.rule_of_applications leftKey rightKey
    apply Related.congr hasRule
    intro pair member
    have inMap : (table.key pair.1, table.key pair.2) ∈
        row.map (fun pair => (table.key pair.1, table.key pair.2)) :=
      List.mem_map.mpr ⟨pair, member, rfl⟩
    rw [entries] at inMap
    obtain ⟨slot, _, keyEq⟩ := List.mem_map.mp inMap
    exact ih slot.val slot.property pair.1 pair.2 (congrArg Prod.fst keyEq).symm
      (congrArg Prod.snd keyEq).symm

/-- On typed terms in the supplied subterm table, the computed equality test
agrees exactly with the least ground congruence of the event. -/
theorem TermTable.closure_iff [DecidableEq Var] {n : Nat}
    {atoms : List (TermAtom Value graph)} (table : TermTable n atoms) {x : Var}
    {a b : Term Value graph x} {i j : Fin n} (left : table.key i = ⟨x, a⟩)
    (right : table.key j = ⟨x, b⟩) :
    (closure table.rules).read i j = true ↔ Derives atoms a b := by
  rw [closure_read_iff]
  constructor
  · intro related
    have proof := table.sound related
    rw [left, right] at proof
    exact keyDerives_iff.mp proof
  · intro proof
    exact table.complete proof i j left right

private def isNamed : TermKey Value graph → Bool
  | ⟨_, .constant _ _⟩ => true
  | ⟨_, .mechanism _ _⟩ => false

private theorem isNamed_iff {key : TermKey Value graph} :
    isNamed key = true ↔ ∃ (x : Var) (value : Value x), key = ⟨x, .constant x value⟩ := by
  rcases key with ⟨x, term⟩
  cases term with
  | constant x value =>
    exact ⟨fun _ => ⟨x, value, rfl⟩, fun _ => rfl⟩
  | mechanism x args =>
    constructor
    · intro falseEq
      contradiction
    · rintro ⟨y, value, equal⟩
      cases equal

/-- Test whether the computed closure equates two distinct same-sort names. -/
def TermTable.inconsistent [DecidableEq Var] {n : Nat}
    {atoms : List (TermAtom Value graph)} (table : TermTable n atoms) : Bool :=
  let matrix := closure table.rules
  (pairs n).any fun pair =>
    matrix.read pair.1 pair.2 &&
      decide (pair.1 ≠ pair.2) &&
      decide ((table.key pair.1).1 = (table.key pair.2).1) &&
      isNamed (table.key pair.1) &&
      isNamed (table.key pair.2)

/-- The executable named-value collision test detects exactly inconsistency. -/
theorem TermTable.inconsistent_iff [DecidableEq Var] {n : Nat}
    {atoms : List (TermAtom Value graph)} (table : TermTable n atoms) :
    table.inconsistent = true ↔ Inconsistent atoms := by
  simp only [inconsistent, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨i, j⟩, _, ⟨⟨⟨⟨related, different⟩, sort⟩, leftNamed⟩, rightNamed⟩⟩
    obtain ⟨x, a, leftKey⟩ := isNamed_iff.mp leftNamed
    obtain ⟨y, b, rightKey⟩ := isNamed_iff.mp rightNamed
    change (table.key i).1 = (table.key j).1 at sort
    rw [leftKey, rightKey] at sort
    change x = y at sort
    subst y
    have distinct : a ≠ b := by
      intro equal
      subst b
      exact different (table.keyInjective (leftKey.trans rightKey.symm))
    exact ⟨x, a, b, distinct, (table.closure_iff leftKey rightKey).mp related⟩
  · rintro ⟨x, a, b, different, derives⟩
    have appears := derives_appears derives
    obtain ⟨i, leftKey⟩ := (table.covers _).mp appears.1
    obtain ⟨j, rightKey⟩ := (table.covers _).mp appears.2
    have distinct : i ≠ j := by
      intro equal
      subst j
      have keyEq := leftKey.symm.trans rightKey
      cases keyEq
      exact different rfl
    refine ⟨(i, j), mem_pairs _, ⟨⟨⟨⟨(table.closure_iff leftKey rightKey).mpr derives,
      distinct⟩, ?_⟩, isNamed_iff.mpr ⟨x, a, leftKey⟩⟩, isNamed_iff.mpr ⟨x, b, rightKey⟩⟩⟩
    change (table.key i).1 = (table.key j).1
    rw [leftKey, rightKey]

#print axioms closure_read_iff
#print axioms TermTable.closure_iff
#print axioms TermTable.inconsistent_iff

end CtfLean.ExecutableCongruence
