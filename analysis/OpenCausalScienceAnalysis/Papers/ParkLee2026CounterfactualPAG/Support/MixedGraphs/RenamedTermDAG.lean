import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.TermDAGEvaluation
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ComparisonCongruence

/-! Instantiating the names of a typed term DAG preserves its nodes, its
queried terms, and the symbolic consistency of its district factors. -/

namespace CtfLean.RenamedTermDAG

open WorldTerms TermDAGEvaluation DomainExtension ComparisonCongruence

universe u v w
variable {V : Type u} {Name : V → Type v} {Value : V → Type w}
variable {graph : Graph V} {retained : V → Prop}
variable (names : ∀ x, Name x → Value x)

def renameArgument {x : V} : Argument Name retained x → Argument Value retained x
  | .named a => .named (names x a)
  | .node hx => .node hx

def renameDAG (dag : TermDAG Name graph retained) : TermDAG Value graph retained where
  args x hx p edge := renameArgument names (dag.args x hx p edge)
  query x hx := (dag.query x hx).map (names x)

@[simp] theorem renameDAG_term (dag : TermDAG Name graph retained) (x : V) (hx : retained x) :
    (renameDAG names dag).term x hx = mapTerm names (dag.term x hx) := by
  refine (InvImage.wf graph.rank Nat.lt_wfRel.wf).induction
    (C := fun z => ∀ present, (renameDAG names dag).term z present = mapTerm names (dag.term z present)) x ?_ hx
  intro y ih present
  rw [TermDAG.term, TermDAG.term]
  simp only [mapTerm]
  congr 1
  funext p edge
  cases h : dag.args y present p edge with
  | named => simp [renameDAG, renameArgument, h, mapTerm]
  | node hp =>
    simpa only [renameDAG, renameArgument, h] using ih p (graph.parentBefore edge) hp

private theorem renameDAG_query (dag : TermDAG Name graph retained) (x : V) (hx : retained x) (b : Value x) :
    (renameDAG names dag).query x hx = some b ↔
      ∃ a, dag.query x hx = some a ∧ names x a = b := by
  cases happens : dag.query x hx with
  | none => simp [renameDAG, happens]
  | some a => simp [renameDAG, happens]

theorem renameDAG_represents (dag : TermDAG Name graph retained) (atoms : List (TermAtom Name graph))
    (represents : Represents dag atoms) : Represents (renameDAG names dag) (atoms.map (renameAtom names)) := by
  intro atom
  constructor
  · intro listed
    obtain ⟨original, found, rfl⟩ := List.mem_map.mp listed
    obtain ⟨x, hx, a, required, rfl⟩ := (represents _).mp found
    exact ⟨x, hx, names x a, (renameDAG_query names dag x hx _).mpr ⟨a, required, rfl⟩,
      by simp [renameAtom]⟩
  · rintro ⟨x, hx, b, required, rfl⟩
    obtain ⟨a, queried, namesValue⟩ := (renameDAG_query names dag x hx b).mp required
    refine List.mem_map.mpr ⟨⟨x, dag.term x hx, a⟩, (represents _).mpr ⟨x, hx, a, queried, rfl⟩, ?_⟩
    simp [renameAtom, namesValue]

private theorem nodeSetting_rename (dag : TermDAG Name graph retained) (x : V) (hx : retained x) :
    (renameDAG names dag).nodeSetting x hx = renameArgument names (dag.nodeSetting x hx) := by
  cases required : dag.query x hx <;> simp [TermDAG.nodeSetting, renameDAG, renameArgument, required]

private theorem argSetting_rename (dag : TermDAG Name graph retained) (x : V) (hx : retained x)
    (p : V) (edge : graph.parent p x) :
    (renameDAG names dag).argSetting x hx p edge = renameArgument names (dag.argSetting x hx p edge) := by
  cases arg : dag.args x hx p edge with
  | named => simp [TermDAG.argSetting, renameDAG, renameArgument, arg]
  | node hp =>
    simpa [TermDAG.argSetting, renameDAG, renameArgument, arg] using nodeSetting_rename names dag p hp

private theorem requested_rename (dag : TermDAG Name graph retained) (block : V → Prop)
    (x : V) (setting : Argument Value retained x)
    (requested : Requested (renameDAG names dag) block x setting) :
    ∃ original, Requested dag block x original ∧ renameArgument names original = setting := by
  rcases requested with ⟨present, inside, rfl⟩ | ⟨y, present, inside, edge, rfl⟩
  · exact ⟨_, Or.inl ⟨present, inside, rfl⟩, (nodeSetting_rename names dag x present).symm⟩
  · exact ⟨_, Or.inr ⟨y, present, inside, edge, rfl⟩, (argSetting_rename names dag y present x edge).symm⟩

theorem renameDAG_symbolicallyConsistent (dag : TermDAG Name graph retained) (block : V → Prop)
    (consistent : SymbolicallyConsistent dag block) : SymbolicallyConsistent (renameDAG names dag) block := by
  intro x left right hl hr
  obtain ⟨oldLeft, hl', leftEq⟩ := requested_rename names dag block x left hl
  obtain ⟨oldRight, hr', rightEq⟩ := requested_rename names dag block x right hr
  exact leftEq.symm.trans ((congrArg (renameArgument names) (consistent x oldLeft oldRight hl' hr')).trans rightEq)

private theorem map_requested (dag : TermDAG Name graph retained) (block : V → Prop)
    {x : V} {setting : Argument Name retained x}
    (requested : Requested dag block x setting) :
    Requested (renameDAG names dag) block x (renameArgument names setting) := by
  rcases requested with ⟨present, inside, rfl⟩ | ⟨y, present, inside, edge, rfl⟩
  · exact .inl ⟨present, inside, (nodeSetting_rename names dag x present).symm⟩
  · exact .inr ⟨y, present, inside, edge, (argSetting_rename names dag y present x edge).symm⟩

private theorem renameArgument_injective (injective : ∀ x, Function.Injective (names x)) (x : V) :
    Function.Injective (renameArgument names (retained := retained) (x := x)) := by
  intro left right same
  cases left with
  | named a =>
    cases right with
    | named b => exact congrArg Argument.named (injective x (Argument.named.inj same))
    | node _ => cases same
  | node _ =>
    cases right with
    | named _ => cases same
    | node _ => rfl

/-- An injective instantiation preserves a failing symbolic row test too. -/
theorem renameDAG_symbolicallyConsistent_iff (injective : ∀ x, Function.Injective (names x))
    (dag : TermDAG Name graph retained) (block : V → Prop) :
    SymbolicallyConsistent (renameDAG names dag) block ↔ SymbolicallyConsistent dag block := by
  refine ⟨?_, renameDAG_symbolicallyConsistent names dag block⟩
  intro after x left right requestedLeft requestedRight
  apply renameArgument_injective names injective x
  exact after x _ _ (map_requested names dag block requestedLeft)
    (map_requested names dag block requestedRight)

#print axioms renameDAG_term
#print axioms renameDAG_represents
#print axioms renameDAG_symbolicallyConsistent
#print axioms renameDAG_symbolicallyConsistent_iff

end CtfLean.RenamedTermDAG
