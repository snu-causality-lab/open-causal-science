import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.KernelFactorization
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.FiniteEventSums
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.FiniteLists

/-!
# Evaluation of an Evidence term DAG

A retained variable indexes one mechanism node. A parent slot is either a
named constant or the node for that parent variable. The DAG and its
c-component partition are supplied. The success derivation only uses
symbolic consistency of each block and independence of separated blocks.
-/

namespace CtfLean.TermDAGEvaluation

open Lean.Grind

open WorldTerms KernelSemantics FiniteExogenous KernelFactorization FiniteEventSums

universe u v w l d

variable {Var : Type u} {Value : Var → Type v} {Exo : Type w} {graph : Graph Var}
variable {retained : Var → Prop}

/-- A named constant and the value of a retained variable are distinct settings. -/
inductive Argument (Value : Var → Type v) (retained : Var → Prop) (x : Var) where
  | named (value : Value x)
  | node (present : retained x)

structure TermDAG (Value : Var → Type v) (graph : Graph Var) (retained : Var → Prop) where
  args : (x : Var) → retained x → (p : Var) → graph.parent p x → Argument Value retained p
  query : (x : Var) → retained x → Option (Value x)

abbrev Assignment (Value : Var → Type v) (retained : Var → Prop) :=
  (x : Var) → retained x → Value x

def Argument.value (assignment : Assignment Value retained) {x : Var} :
    Argument Value retained x → Value x
  | .named a => a
  | .node hx => assignment x hx

def TermDAG.term (dag : TermDAG Value graph retained) (x : Var) (hx : retained x) :
    Term Value graph x :=
  .mechanism x fun p edge =>
    match dag.args x hx p edge with
    | .named a => .constant p a
    | .node hp => term dag p hp
termination_by graph.rank x
decreasing_by exact graph.parentBefore edge

def TermDAG.values (dag : TermDAG Value graph retained) (model : Model Value Exo graph)
    (state : Exo) : Assignment Value retained :=
  fun x hx => (dag.term x hx).eval model state

def AgreesWithQuery (dag : TermDAG Value graph retained) (assignment : Assignment Value retained) :
    Prop :=
  ∀ x hx value, dag.query x hx = some value → assignment x hx = value

def TermDAG.holds (dag : TermDAG Value graph retained) (model : Model Value Exo graph)
    (state : Exo) : Prop :=
  AgreesWithQuery dag (dag.values model state)

def TermDAG.assignmentHolds (dag : TermDAG Value graph retained) (model : Model Value Exo graph)
    (assignment : Assignment Value retained) (state : Exo) : Prop :=
  ∀ x hx, dag.values model state x hx = assignment x hx

def TermDAG.mechanismHolds (dag : TermDAG Value graph retained) (model : Model Value Exo graph)
    (assignment : Assignment Value retained) (state : Exo) (x : Var) (hx : retained x) : Prop :=
  model.mechanism x state (fun p edge => (dag.args x hx p edge).value assignment) =
    assignment x hx

private theorem node_values_eq_mechanism (dag : TermDAG Value graph retained)
    (model : Model Value Exo graph) (state : Exo) (x : Var) (hx : retained x) :
    dag.values model state x hx =
      model.mechanism x state (fun p edge => (dag.args x hx p edge).value (dag.values model state)) := by
  unfold TermDAG.values
  rw [TermDAG.term]
  simp only [Term.eval]
  apply congrArg (model.mechanism x state)
  funext p edge
  cases dag.args x hx p edge <;> rfl

private theorem arg_values_eq {x : Var} (arg : Argument Value retained x)
    {left right : Assignment Value retained}
    (equal : ∀ hx, left x hx = right x hx) : arg.value left = arg.value right := by
  cases arg with
  | named => rfl
  | node hx => exact equal hx

/-- At a unit, a complete term-node assignment agrees with the model exactly
when each selected response-function row has its assigned output. -/
theorem assignment_holds_iff_mechanisms (dag : TermDAG Value graph retained)
    (model : Model Value Exo graph) (state : Exo) (assignment : Assignment Value retained) :
    dag.assignmentHolds model assignment state ↔ ∀ x hx,
      dag.mechanismHolds model assignment state x hx := by
  constructor
  · intro chosen x hx
    unfold TermDAG.mechanismHolds
    rw [← chosen x hx, node_values_eq_mechanism]
    apply congrArg (model.mechanism x state)
    funext p edge
    exact arg_values_eq _ (fun hp => (chosen p hp).symm)
  · intro consistent
    refine fun x => (InvImage.wf graph.rank Nat.lt_wfRel.wf).induction
      (C := fun y => ∀ hy, dag.values model state y hy = assignment y hy) x ?_
    intro x ih hx
    rw [node_values_eq_mechanism]
    refine (congrArg (model.mechanism x state) ?_).trans (consistent x hx)
    funext p edge
    exact arg_values_eq _ (ih p (graph.parentBefore edge))

theorem assignments_disjoint (dag : TermDAG Value graph retained)
    (model : Model Value Exo graph) (state : Exo) {left right : Assignment Value retained}
    (first : dag.assignmentHolds model left state) (second : dag.assignmentHolds model right state) :
    left = right := by
  funext x hx
  exact (first x hx).symm.trans (second x hx)

/-- Summation ranges over exactly the assignments which agree with the query. -/
theorem event_iff_assignment (dag : TermDAG Value graph retained) (model : Model Value Exo graph)
    (state : Exo) (assignments : List (Assignment Value retained))
    (covers : ∀ assignment, assignment ∈ assignments ↔ AgreesWithQuery dag assignment) :
    dag.holds model state ↔
      ∃ assignment ∈ assignments, dag.assignmentHolds model assignment state := by
  constructor
  · intro holds
    exact ⟨dag.values model state, (covers _).mpr holds, fun _ _ => rfl⟩
  · rintro ⟨assignment, mem, selected⟩ x hx value fixed
    exact (selected x hx).trans ((covers _).mp mem x hx value fixed)

/-- Finite variable domains supply an enumeration of precisely the node
assignments in the displayed sum, including when some domains are singletons. -/
theorem finite_query_assignments (dag : TermDAG Value graph retained)
    (variables : Enumerated Var) (domains : ∀ x, Enumerated (Value x))
    (fallback : Valuation Value) :
    ∃ assignments : List (Assignment Value retained), assignments.Nodup ∧
      ∀ assignment, assignment ∈ assignments ↔ AgreesWithQuery dag assignment := by
  classical
  obtain ⟨fullRows, allRows⟩ := enumerated_pi variables domains fallback
  let restrict : Valuation Value → Assignment Value retained := fun row x _ => row x
  have restrictsTo (assignment : Assignment Value retained) :
      assignment ∈ fullRows.map restrict := by
    let row (x : Var) := if hx : retained x then assignment x hx else fallback x
    refine List.mem_map.mpr ⟨row, allRows row, ?_⟩
    funext x hx
    simp only [restrict, row, dite_eq_left hx]
  obtain ⟨assignments, unique, same⟩ := FiniteLists.nodup_with_same_members
    ((fullRows.map restrict).filter (fun assignment => decide (AgreesWithQuery dag assignment)))
  refine ⟨assignments, unique, ?_⟩
  intro assignment
  rw [same assignment, List.mem_filter]
  simp only [decide_eq_true_eq]
  exact ⟨And.right, fun agrees => ⟨restrictsTo assignment, agrees⟩⟩

/-- The supplied term list is the list of queried DAG nodes and their values,
up to ordering and duplicates. -/
def Represents (dag : TermDAG Value graph retained) (atoms : List (TermAtom Value graph)) :
    Prop :=
  ∀ atom, atom ∈ atoms ↔ ∃ x hx value,
    dag.query x hx = some value ∧ atom = ⟨x, dag.term x hx, value⟩

theorem termEventHolds_iff_dag (dag : TermDAG Value graph retained)
    (atoms : List (TermAtom Value graph)) (represents : Represents dag atoms)
    (model : Model Value Exo graph) (state : Exo) :
    termEventHolds model state atoms ↔ dag.holds model state := by
  constructor
  · intro h x hx a queried
    exact h ⟨x, dag.term x hx, a⟩ ((represents _).mpr ⟨x, hx, a, queried, rfl⟩)
  · intro h atom mem
    obtain ⟨x, hx, a, queried, rfl⟩ := (represents atom).mp mem
    exact h x hx a queried

/-- A queried node's symbol is its named value. An unqueried node keeps
its own summation variable. -/
def TermDAG.nodeSetting (dag : TermDAG Value graph retained) (x : Var) (hx : retained x) :
    Argument Value retained x :=
  match dag.query x hx with
  | some a => .named a
  | none => .node hx

def TermDAG.argSetting (dag : TermDAG Value graph retained) (x : Var) (hx : retained x)
    (p : Var) (edge : graph.parent p x) : Argument Value retained p :=
  match dag.args x hx p edge with
  | .named a => .named a
  | .node hp => dag.nodeSetting p hp

/-- The output and the parent slots of each mechanism in a block all
prescribe settings for that block's ordinary kernel row. -/
def Requested (dag : TermDAG Value graph retained) (block : Var → Prop)
    (x : Var) (setting : Argument Value retained x) : Prop :=
  (∃ hx : retained x, block x ∧ setting = dag.nodeSetting x hx) ∨
  (∃ (y : Var) (hy : retained y), block y ∧ ∃ edge : graph.parent x y,
    setting = dag.argSetting y hy x edge)

def SymbolicallyConsistent (dag : TermDAG Value graph retained) (block : Var → Prop) : Prop :=
  ∀ x first second, Requested dag block x first → Requested dag block x second → first = second

/-- Choose the value of the one requested symbol where it exists. All other
values in the ambient row are arbitrary and have no effect on the kernel. -/
noncomputable def fullRow (dag : TermDAG Value graph retained) (block : Var → Prop)
    (assignment : Assignment Value retained) (fallback : Valuation Value) : Valuation Value := by
  classical
  exact fun x => if present : ∃ setting, Requested dag block x setting
    then (Classical.choose present).value assignment else fallback x

private theorem fullRow_eq_requested (dag : TermDAG Value graph retained) (block : Var → Prop)
    (consistent : SymbolicallyConsistent dag block) (assignment : Assignment Value retained)
    (fallback : Valuation Value) {x : Var} {setting : Argument Value retained x}
    (requested : Requested dag block x setting) :
    fullRow dag block assignment fallback x = setting.value assignment := by
  have present : ∃ setting, Requested dag block x setting := ⟨setting, requested⟩
  unfold fullRow
  rw [dite_eq_left present, consistent x _ _ (Classical.choose_spec present) requested]

private theorem nodeSetting_value (dag : TermDAG Value graph retained)
    (assignment : Assignment Value retained) (agrees : AgreesWithQuery dag assignment)
    (x : Var) (hx : retained x) :
    (dag.nodeSetting x hx).value assignment = assignment x hx := by
  unfold TermDAG.nodeSetting
  split
  · rename_i a receives
    exact (agrees x hx a receives).symm
  · rfl

private theorem argSetting_value (dag : TermDAG Value graph retained)
    (assignment : Assignment Value retained) (agrees : AgreesWithQuery dag assignment)
    (x : Var) (hx : retained x) (p : Var) (edge : graph.parent p x) :
    (dag.argSetting x hx p edge).value assignment = (dag.args x hx p edge).value assignment := by
  unfold TermDAG.argSetting
  cases dag.args x hx p edge with
  | named => rfl
  | node hp => exact nodeSetting_value dag assignment agrees p hp

theorem fullRow_output (dag : TermDAG Value graph retained) (block : Var → Prop)
    (consistent : SymbolicallyConsistent dag block) (assignment : Assignment Value retained)
    (agrees : AgreesWithQuery dag assignment) (fallback : Valuation Value)
    (x : Var) (hx : retained x) (inBlock : block x) :
    fullRow dag block assignment fallback x = assignment x hx :=
  (fullRow_eq_requested dag block consistent assignment fallback (.inl ⟨hx, inBlock, rfl⟩)).trans
    (nodeSetting_value dag assignment agrees x hx)

theorem fullRow_parent (dag : TermDAG Value graph retained) (block : Var → Prop)
    (consistent : SymbolicallyConsistent dag block) (assignment : Assignment Value retained)
    (agrees : AgreesWithQuery dag assignment) (fallback : Valuation Value)
    (x : Var) (hx : retained x) (inBlock : block x) (p : Var) (edge : graph.parent p x) :
    fullRow dag block assignment fallback p = (dag.args x hx p edge).value assignment :=
  (fullRow_eq_requested dag block consistent assignment fallback
      (.inr ⟨x, hx, inBlock, edge, rfl⟩)).trans
    (argSetting_value dag assignment agrees x hx p edge)

private theorem block_mechanisms_iff_parent_row (dag : TermDAG Value graph retained)
    (model : Model Value Exo graph) (state : Exo) (block : Var → Prop)
    (subset : ∀ x, block x → retained x)
    (consistent : SymbolicallyConsistent dag block) (assignment : Assignment Value retained)
    (agrees : AgreesWithQuery dag assignment) (fallback : Valuation Value) :
    let row := fullRow dag block assignment fallback
    (∀ x (hb : block x), dag.mechanismHolds model assignment state x (subset x hb)) ↔
      (∀ x, block x → model.mechanism x state (fun p _ => row p) = row x) := by
  dsimp only
  have atNode (x : Var) (hb : block x) :
      model.mechanism x state (fun p _ => fullRow dag block assignment fallback p) =
      model.mechanism x state (fun p edge => (dag.args x (subset x hb) p edge).value assignment) := by
    apply congrArg (model.mechanism x state)
    funext p edge
    exact fullRow_parent dag block consistent assignment agrees fallback x (subset x hb) hb p edge
  constructor
  · intro all x hb
    rw [atNode x hb, fullRow_output dag block consistent assignment agrees fallback x (subset x hb) hb]
    exact all x hb
  · intro all x hb
    have row := all x hb
    rwa [atNode x hb, fullRow_output dag block consistent assignment agrees fallback x (subset x hb) hb] at row

/-- Each consistent block in a selected assignment is one ordinary kernel event. -/
theorem block_mechanisms_iff_kernel (dag : TermDAG Value graph retained)
    (model : Model Value Exo graph) (state : Exo) (block : Var → Prop) [DecidablePred block]
    (subset : ∀ x, block x → retained x)
    (consistent : SymbolicallyConsistent dag block) (assignment : Assignment Value retained)
    (agrees : AgreesWithQuery dag assignment) (fallback : Valuation Value) :
    let row := fullRow dag block assignment fallback
    (∀ x (hb : block x), dag.mechanismHolds model assignment state x (subset x hb)) ↔
      (∀ x, block x → runHard model state (clampOutside block row) x = row x) :=
  (block_mechanisms_iff_parent_row dag model state block subset consistent assignment agrees
    fallback).trans (kernel_event_iff_parent_constraints model state block _).symm

variable {Weight : Type} [Semiring Weight] [LE Weight]

abbrev Compatible (localModel : LocalModel.{u, v, w, l} Value Exo graph)
    (law : FiniteLaw Exo Weight) (bidirected : Var → Var → Prop) : Prop :=
  ∀ left right, Nonadjacent bidirected left right →
    Independent (mass law) (localModel.stateBlock left) (localModel.stateBlock right)

private theorem blockUnion_nonadjacent (bidirected : Var → Var → Prop)
    (head : Var → Prop) (tail : List (Var → Prop))
    (separate : ∀ other ∈ tail, Nonadjacent bidirected head other) :
    Nonadjacent bidirected head (unionOf tail) := by
  constructor
  · rintro x here ⟨other, mem, there⟩
    exact (separate other mem).1 x here there
  · rintro x y here ⟨other, mem, there⟩
    exact (separate other mem).2 x y here there

/-- Block independence factors an arbitrary local event for each block.
In particular, different blocks can use different full kernel rows. -/
theorem block_event_product (localModel : LocalModel.{u, v, w, l} Value Exo graph)
    (law : FiniteLaw Exo Weight) (bidirected : Var → Var → Prop)
    (compatible : Compatible localModel law bidirected)
    (events : (block : Var → Prop) →
      ((x : Subtype block) → localModel.Local x.val) → Prop)
    (blocks : List (Var → Prop)) (separated : blocks.Pairwise (Nonadjacent bidirected)) :
    mass law (fun state => ∀ block ∈ blocks, events block (localModel.stateBlock block state)) =
      (blocks.map fun block => mass law (fun state => events block
        (localModel.stateBlock block state))).prod := by
  induction blocks with
  | nil =>
    have emptyBlockEvent : (fun state => ∀ block ∈ ([] : List (Var → Prop)),
        events block (localModel.stateBlock block state)) = fun _ => True := by
      funext state
      apply propext
      exact ⟨fun _ => trivial, fun _ _ mem => (List.not_mem_nil mem).elim⟩
    rw [emptyBlockEvent]
    change mass law (fun _ => True) = 1
    unfold mass
    exact (@eventMass_eq_of_equivalence Exo Weight _ _ _ _ law (fun _ => True) (fun _ => True)
      (fun _ => Classical.propDecidable True) (fun _ => inferInstance)
      (fun _ => Iff.rfl)).trans law.normalized
  | cons head tail ih =>
    obtain ⟨headSeparated, tailSeparated⟩ := List.pairwise_cons.mp separated
    let tailEvent (coordinates : (x : Subtype (unionOf tail)) → localModel.Local x.val) : Prop :=
      ∀ block (mem : block ∈ tail),
        events block (fun x => coordinates ⟨x.val, ⟨block, mem, x.property⟩⟩)
    have factor := compatible head (unionOf tail)
      (blockUnion_nonadjacent bidirected head tail headSeparated) (events head) tailEvent
    calc
      _ = mass law (fun state => events head (localModel.stateBlock head state) ∧
          tailEvent (localModel.stateBlock (unionOf tail) state)) := by
        apply congrArg (mass law)
        funext state
        apply propext
        constructor
        · intro h
          exact ⟨h head List.mem_cons_self, fun block mem => h block (List.mem_cons_of_mem _ mem)⟩
        · rintro ⟨here, later⟩ block membership
          rcases List.mem_cons.mp membership with rfl | mem
          · exact here
          · exact later block mem
      _ = _ := by
        rw [factor]
        change _ * mass law (fun state =>
          ∀ block ∈ tail, events block (localModel.stateBlock block state)) = _
        rw [ih tailSeparated]
        rfl

private def blockRows (localModel : LocalModel.{u, v, w, l} Value Exo graph)
    (block : Var → Prop) (row : Valuation Value)
    (coordinates : (x : Subtype block) → localModel.Local x.val) : Prop :=
  ∀ x : Subtype block, localModel.mechanism x.val (coordinates x) (fun p _ => row p) = row x.val

private theorem blockRows_mass (localModel : LocalModel.{u, v, w, l} Value Exo graph)
    (law : FiniteLaw Exo Weight) (block : Var → Prop) (row : Valuation Value) :
    mass law (fun state => blockRows localModel block row (localModel.stateBlock block state)) =
      kernelMass localModel.toModel law block row := by
  classical
  unfold mass kernelMass
  apply eventMass_eq_of_equivalence
  intro state
  rw [kernel_event_iff_parent_constraints]
  exact ⟨fun h x hx => h ⟨x, hx⟩, fun h x => h x.val x.property⟩

/-- For a single full node assignment, the components may prescribe different
values of shared external parents. Its mass is the product of the kernels
at the separate full rows induced by symbolic consistency. -/
theorem assignment_mass_eq_kernel_product (dag : TermDAG Value graph retained)
    (localModel : LocalModel.{u, v, w, l} Value Exo graph)
    (law : FiniteLaw Exo Weight) (bidirected : Var → Var → Prop)
    (compatible : Compatible localModel law bidirected)
    (blocks : List (Var → Prop)) (separated : blocks.Pairwise (Nonadjacent bidirected))
    (coversBlocks : ∀ x, retained x ↔ unionOf blocks x)
    (consistent : ∀ block ∈ blocks, SymbolicallyConsistent dag block)
    (assignment : Assignment Value retained) (agrees : AgreesWithQuery dag assignment)
    (fallback : Valuation Value) :
    mass law (dag.assignmentHolds localModel.toModel assignment) =
      (blocks.map fun block => kernelMass localModel.toModel law block
        (fullRow dag block assignment fallback)).prod := by
  let events (block : Var → Prop) :=
    blockRows localModel block (fullRow dag block assignment fallback)
  calc
    _ = mass law (fun state => ∀ block ∈ blocks, events block (localModel.stateBlock block state)) := by
      apply congrArg (mass law)
      funext state
      apply propext
      rw [assignment_holds_iff_mechanisms]
      have blockPoints (b : Var → Prop) (mem : b ∈ blocks) :
          (∀ x (hx : b x), dag.mechanismHolds localModel.toModel assignment state x
            ((coversBlocks x).mpr ⟨b, mem, hx⟩)) ↔ events b (localModel.stateBlock b state) := by
        apply (block_mechanisms_iff_parent_row dag localModel.toModel state b
          (fun x hx => (coversBlocks x).mpr ⟨b, mem, hx⟩) (consistent b mem) assignment agrees
          fallback).trans
        exact ⟨fun h x => h x.val x.property, fun h x hx => h ⟨x, hx⟩⟩
      constructor
      · intro h b mem
        exact (blockPoints b mem).mp (fun x hx => h x ((coversBlocks x).mpr ⟨b, mem, hx⟩))
      · intro h x hx
        obtain ⟨b, mem, hb⟩ := (coversBlocks x).mp hx
        exact (blockPoints b mem).mpr (h b mem) x hb
    _ = _ := by
      rw [block_event_product localModel law bidirected compatible events blocks separated]
      apply congrArg List.prod
      apply List.map_congr_left
      intro block _
      exact blockRows_mass localModel law block (fullRow dag block assignment fallback)

/-- The unconditional success formula sums one ordinary-kernel product for
each complete node assignment compatible with the queried values. -/
theorem dag_event_mass_eq_kernel_sum [Std.IsPreorder Weight] [OrderedAdd Weight]
    (dag : TermDAG Value graph retained)
    (localModel : LocalModel.{u, v, w, l} Value Exo graph)
    (law : FiniteLaw Exo Weight) (bidirected : Var → Var → Prop)
    (compatible : Compatible localModel law bidirected)
    (blocks : List (Var → Prop)) (separated : blocks.Pairwise (Nonadjacent bidirected))
    (coversBlocks : ∀ x, retained x ↔ unionOf blocks x)
    (consistent : ∀ block ∈ blocks, SymbolicallyConsistent dag block)
    (assignments : List (Assignment Value retained)) (nodup : assignments.Nodup)
    (covers : ∀ assignment, assignment ∈ assignments ↔ AgreesWithQuery dag assignment)
    (fallback : Valuation Value) :
    mass law (dag.holds localModel.toModel) =
      (assignments.map fun assignment => (blocks.map fun block =>
        kernelMass localModel.toModel law block (fullRow dag block assignment fallback)).prod).sum := by
  rw [eventMass_eq_sum_of_disjoint law assignments (dag.holds localModel.toModel)
    (dag.assignmentHolds localModel.toModel) nodup
    (fun state => event_iff_assignment dag localModel.toModel state assignments covers)
    (fun state _ _ _ _ left right => assignments_disjoint dag localModel.toModel state left right)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro assignment mem
  exact assignment_mass_eq_kernel_product dag localModel law bidirected compatible blocks
    separated coversBlocks consistent assignment ((covers _).mp mem) fallback

/-- A returned expression evaluates the normalized term event if each of its
supplied recovery formulas evaluates the ordinary kernel of that component. -/
theorem normalized_event_mass_eq_available_formula {Data : Type d}
    [Std.IsPreorder Weight] [OrderedAdd Weight]
    (dag : TermDAG Value graph retained) (atoms : List (TermAtom Value graph))
    (represents : Represents dag atoms)
    (localModel : LocalModel.{u, v, w, l} Value Exo graph)
    (law : FiniteLaw Exo Weight) (bidirected : Var → Var → Prop)
    (compatible : Compatible localModel law bidirected)
    (blocks : List (Var → Prop)) (separated : blocks.Pairwise (Nonadjacent bidirected))
    (coversBlocks : ∀ x, retained x ↔ unionOf blocks x)
    (consistent : ∀ block ∈ blocks, SymbolicallyConsistent dag block)
    (assignments : List (Assignment Value retained)) (nodup : assignments.Nodup)
    (covers : ∀ assignment, assignment ∈ assignments ↔ AgreesWithQuery dag assignment)
    (fallback : Valuation Value) (data : Data)
    (recover : (Var → Prop) → Data → Valuation Value → Weight)
    (available : ∀ block ∈ blocks, ∀ row,
      recover block data row = kernelMass localModel.toModel law block row) :
    mass law (fun state => termEventHolds localModel.toModel state atoms) =
      (assignments.map fun assignment => (blocks.map fun block =>
        recover block data (fullRow dag block assignment fallback)).prod).sum := by
  have original : (fun state => termEventHolds localModel.toModel state atoms) =
      dag.holds localModel.toModel := by
    funext state
    exact propext (termEventHolds_iff_dag dag atoms represents localModel.toModel state)
  rw [original, dag_event_mass_eq_kernel_sum dag localModel law bidirected compatible blocks
    separated coversBlocks consistent assignments nodup covers fallback]
  apply congrArg List.sum
  apply List.map_congr_left
  intro assignment _
  apply congrArg List.prod
  apply List.map_congr_left
  intro block mem
  exact (available block mem _).symm

#print axioms assignment_holds_iff_mechanisms
#print axioms event_iff_assignment
#print axioms finite_query_assignments
#print axioms termEventHolds_iff_dag
#print axioms block_mechanisms_iff_kernel
#print axioms block_event_product
#print axioms assignment_mass_eq_kernel_product
#print axioms dag_event_mass_eq_kernel_sum
#print axioms normalized_event_mass_eq_available_formula

end CtfLean.TermDAGEvaluation
