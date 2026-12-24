import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ExecutableTermDAG

/-! Finite settings checks for an ordinary kernel of a typed term DAG. -/

namespace CtfLean.ExecutableKernelGuards

open WorldTerms TermDAGEvaluation ExecutableCongruence

universe u v
variable {V : Type u} {Value : V → Type v} {graph : Graph V} {retained : V → Prop}
variable [DecidableEq V] [∀ x, DecidableEq (Value x)] [DecidablePred retained]
variable (dag : TermDAG Value graph retained) (parents : Parents graph)

/-- Each setting is a named value or the unique node of the given variable. -/
def settingEq {x : V} : Argument Value retained x → Argument Value retained x → Bool
  | .named a, .named b => decide (a = b)
  | .node _, .node _ => true
  | _, _ => false

omit [DecidableEq V] [DecidablePred retained] in
theorem settingEq_true {x : V} (a b : Argument Value retained x) : settingEq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [settingEq]

private def parentSettingAt (x y : V) (retainedY : retained y) (slot : {p : V // graph.parent p y}) :
    Option (Argument Value retained x) :=
  if same : slot.val = x then some (same ▸ dag.argSetting y retainedY slot.val slot.property) else none

/-- Collect exactly the settings imposed by the outputs and parent slots of
one retained district for the specified variable. -/
def requestedSettings (block : List V) (x : V) : List (Argument Value retained x) :=
  (if h : retained x ∧ x ∈ block then [dag.nodeSetting x h.1] else []) ++
    block.flatMap fun y =>
      if retainedY : retained y then (parents y).filterMap (parentSettingAt dag x y retainedY) else []

omit [∀ x, DecidableEq (Value x)] in

theorem mem_requestedSettings (complete : ∀ (x p : V) (edge : graph.parent p x), ⟨p, edge⟩ ∈ parents x)
    (block : List V) (x : V) (setting : Argument Value retained x) :
    setting ∈ requestedSettings dag parents block x ↔ Requested dag (fun w => w ∈ block) x setting := by
  unfold requestedSettings Requested
  rw [List.mem_append]
  constructor
  · rintro (output | parent)
    · left
      by_cases included : retained x ∧ x ∈ block
      · have same : setting = dag.nodeSetting x included.1 := by simpa only [dite_eq_left included, List.mem_singleton] using output
        exact ⟨included.1, included.2, same⟩
      · simp only [dite_eq_right included, List.not_mem_nil] at output
    · right
      obtain ⟨y, inBlock, someSlot⟩ := List.mem_flatMap.mp parent
      by_cases retainedY : retained y
      · rw [dite_eq_left retainedY] at someSlot
        obtain ⟨⟨p, edge⟩, _, read⟩ := List.mem_filterMap.mp someSlot
        by_cases same : p = x
        · subst p
          have read' : dag.argSetting y retainedY x edge = setting := by simpa [parentSettingAt] using read
          exact ⟨y, retainedY, inBlock, edge, read'.symm⟩
        · simp [parentSettingAt, same] at read
      · simp only [dite_eq_right retainedY, List.not_mem_nil] at someSlot
  · rintro (⟨retainedX, inside, eq⟩ | ⟨y, retainedY, inside, edge, eq⟩)
    · have present : retained x ∧ x ∈ block := ⟨retainedX, inside⟩
      exact Or.inl (by simpa only [dite_eq_left present, List.mem_singleton] using eq)
    · apply Or.inr
      apply List.mem_flatMap.mpr
      refine ⟨y, inside, ?_⟩
      rw [dite_eq_left retainedY]
      apply List.mem_filterMap.mpr
      exact ⟨⟨x, edge⟩, complete y x edge, by simp [parentSettingAt, eq]⟩

/-- Compare all requested settings for each variable of the ambient graph. -/
def checkGuard (vertices block : List V) : Bool :=
  vertices.all fun x =>
    let requested := requestedSettings dag parents block x
    requested.all fun first => requested.all fun second => settingEq first second

theorem checkGuard_spec (complete : ∀ (x p : V) (edge : graph.parent p x), ⟨p, edge⟩ ∈ parents x)
    (vertices : List V) (covers : ∀ x, x ∈ vertices) (block : List V) :
    checkGuard dag parents vertices block = true ↔ SymbolicallyConsistent dag (fun x => x ∈ block) := by
  simp only [checkGuard, List.all_eq_true]
  constructor
  · intro valid x first second hf hs
    exact (settingEq_true first second).mp (valid x (covers x) first
      ((mem_requestedSettings dag parents complete block x first).mpr hf) second
      ((mem_requestedSettings dag parents complete block x second).mpr hs))
  · intro consistent x _ first hf second hs
    exact (settingEq_true first second).mpr (consistent x first second
      ((mem_requestedSettings dag parents complete block x first).mp hf)
      ((mem_requestedSettings dag parents complete block x second).mp hs))

#print axioms mem_requestedSettings
#print axioms checkGuard_spec

end CtfLean.ExecutableKernelGuards
