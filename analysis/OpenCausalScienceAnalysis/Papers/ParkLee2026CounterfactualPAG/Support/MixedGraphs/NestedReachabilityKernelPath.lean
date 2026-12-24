import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.NestedIntrinsicClosure
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.KernelPrograms

/-! A recursive ancestral or whole-district step yields an actual
ordinary-kernel path using the exact original parent slots. -/

namespace CtfLean.NestedReachabilityKernelPath

open WorldTerms FiniteExogenous BowDownward LatentProjection MaximalProjectionCompletion
open NestedIntrinsicClosure AridInducingPaths ReachableAridClosures
open DistrictRecovery SinkKernels KernelPrograms

variable {V : Type} {g : Diagram V} {graph : Graph V}

private theorem delete_outside (keep : List V) {outside : List V}
    (ordered : SinkOrder graph outside)
    (disjoint : ∀ x, x ∈ outside → x ∉ keep)
    (noEdges : ∀ x, x ∈ outside → ∀ y, y ∈ keep → ¬ graph.parent x y) :
    KernelPath graph (Spouses g) (outside ++ keep) keep := by
  induction ordered with
  | nil => exact .refl keep
  | @cons x rest fresh sink _ ih =>
    have absent : x ∉ rest ++ keep := by
      simp only [List.mem_append, not_or]
      exact ⟨fresh, disjoint x List.mem_cons_self⟩
    have along : IsSink graph (fun y => y ∈ x :: (rest ++ keep)) x := by
      refine ⟨List.mem_cons_self, ?_⟩
      intro y member
      rw [← List.cons_append, List.mem_append] at member
      exact member.elim (sink.noChild y) (noEdges x List.mem_cons_self y)
    have suffix := ih (fun y inside => disjoint y (List.mem_cons_of_mem _ inside))
      (fun y inside => noEdges y (List.mem_cons_of_mem _ inside))
    exact .step (.sink absent along) suffix

private theorem ancestral_kernel_path (finite : Enumerated V)
    (parents : ∀ x y, graph.parent x y ↔ g.directed x y)
    {current keep : V → Prop} (step : RandomAncestral g current keep)
    (source : List V) (initial : ∀ x, x ∈ source ↔ current x) :
    ∃ remaining, (∀ x, x ∈ remaining ↔ keep x) ∧ KernelPath graph (Spouses g) source remaining := by
  classical
  obtain ⟨removed, ordered, howRemoved⟩ := exists_sinkOrder (graph := graph) finite (fun x => current x ∧ ¬ keep x)
  obtain ⟨retained, _ordered, howRetained⟩ := exists_sinkOrder (graph := graph) finite keep
  have reorder : KernelMove graph (Spouses g) source (removed ++ retained) := by
    apply KernelMove.reorder
    intro x
    rw [initial x, List.mem_append, howRemoved x, howRetained x]
    constructor
    · intro old
      by_cases still : keep x
      · exact Or.inr still
      · exact Or.inl ⟨old, still⟩
    · exact fun either => either.elim And.left (step.1 x)
  have disjoint (x : V) (inside : x ∈ removed) : x ∉ retained :=
    fun remained => ((howRemoved x).mp inside).2 ((howRetained x).mp remained)
  have noEdges (x : V) (inside : x ∈ removed) (y : V) (remained : y ∈ retained) : ¬ graph.parent x y := by
    intro edge
    obtain ⟨xCurrent, xRemoved⟩ := (howRemoved x).mp inside
    have yKept := (howRetained y).mp remained
    exact xRemoved (step.2 x y xCurrent yKept
      (.tail (.refl x) ⟨xCurrent, step.1 y yKept, (parents x y).mp edge⟩))
  exact ⟨retained, howRetained, .step reorder (delete_outside retained ordered disjoint noEdges)⟩

private theorem district_kernel_path (finite : Enumerated V)
    {current keep : V → Prop} (step : DistrictOf g current keep)
    (source : List V) (initial : ∀ x, x ∈ source ↔ current x) :
    ∃ remaining, (∀ x, x ∈ remaining ↔ keep x) ∧ KernelPath graph (Spouses g) source remaining := by
  obtain ⟨center, _, members⟩ := step
  obtain ⟨ordered, topo, howOrdered⟩ := exists_sinkOrder (graph := graph) finite current
  obtain ⟨retained, _, howRetained⟩ := exists_sinkOrder (graph := graph) finite keep
  have reorder : KernelMove graph (Spouses g) source ordered :=
    .reorder (fun x => (initial x).trans (howOrdered x).symm)
  have extract : KernelMove graph (Spouses g) ordered retained := by
    apply KernelMove.district topo
    · intro x inRetained
      exact (howOrdered x).mpr ((members x).mp ((howRetained x).mp inRetained)).1
    · constructor
      · exact fun _ kept rest => rest.2 kept
      · intro x y inRetained outside
        have xData := (members x).mp ((howRetained x).mp inRetained)
        have yCurrent := (howOrdered y).mp outside.1
        have blocked (arrow : Spouses g x y) : False :=
          outside.2 ((howRetained y).mpr ((members y).mpr ⟨yCurrent, .tail xData.2 ⟨xData.1, yCurrent, arrow⟩⟩))
        exact ⟨blocked, fun arrow => blocked (arrow.elim Or.inr Or.inl)⟩
  exact ⟨retained, howRetained, .step reorder (.step extract (.refl retained))⟩

theorem recursive_reachable_has_kernel_path (finite : Enumerated V)
    (parents : ∀ x y, graph.parent x y ↔ g.directed x y)
    {current keep : V → Prop} (route : RecursiveReachable g current keep)
    (source : List V) (initial : ∀ x, x ∈ source ↔ current x) :
    ∃ remaining, (∀ x, x ∈ remaining ↔ keep x) ∧ KernelPath graph (Spouses g) source remaining := by
  induction route generalizing source with
  | here => exact ⟨source, initial, .refl source⟩
  | marginalize step _ ih =>
    obtain ⟨now, how, path⟩ := ancestral_kernel_path finite parents step source initial
    obtain ⟨last, actual, suffix⟩ := ih now how
    exact ⟨last, actual, path.append suffix⟩
  | district step _ ih =>
    obtain ⟨now, how, path⟩ := district_kernel_path (graph := graph) finite step source initial
    obtain ⟨last, actual, suffix⟩ := ih now how
    exact ⟨last, actual, path.append suffix⟩

theorem remove_recursive_head_is_ancestral {current : V → Prop} :
    RandomAncestral g current (fun x => current x ∧ ¬ RecursiveHead g current x) := by
  classical
  refine ⟨fun _ selected => selected.1, ?_⟩
  intro x y xPresent ySelected path
  refine ⟨xPresent, ?_⟩
  intro sterile
  have onlyDescendant {z : V} (walk : Ancestor (WithinDirected g current) x z) : x = z := by
    induction walk with
    | refl => rfl
    | tail _ edge prior => exact (sterile.2 _ edge.2.1 (prior.symm ▸ edge.2.2)).elim
  exact ySelected.2 (onlyDescendant path ▸ sterile)

#print axioms recursive_reachable_has_kernel_path
#print axioms remove_recursive_head_is_ancestral

end CtfLean.NestedReachabilityKernelPath
