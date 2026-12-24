import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ExecutableGraphReachability
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.IdentifyTrace
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RestrictedTauKernels

/-! Executable Identify on a complete vertex listing and Boolean edge
tables. Empty, disconnected, and omitted targets have an explicit outcome. -/

namespace CtfLean.ExecutableIdentify

open IntrinsicSinks IdentifyTrace IdentifyAncestralFixing ExecutableGraphReachability RestrictedTauKernels

variable {V : Type} [DecidableEq V]

structure EdgeTable (V : Type) where
  directed : V → V → Bool
  bidirected : V → V → Bool

def EdgeTable.graph (table : EdgeTable V) : Graph V :=
  ⟨fun x y => table.directed x y = true, fun x y => table.bidirected x y = true⟩

abbrev asSet (nodes : List V) : V → Prop := fun x => x ∈ nodes

def sameVertices (left right : List V) : Bool :=
  left.all (fun x => decide (x ∈ right)) && right.all (fun x => decide (x ∈ left))

theorem sameVertices_eq_true_iff (left right : List V) :
    sameVertices left right = true ↔ asSet left = asSet right := by
  simp only [sameVertices, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨forward, backward⟩
    exact funext fun x => propext ⟨forward x, backward x⟩
  · intro equal
    constructor <;> intro x h
    · exact (congrFun equal x).mp h
    · exact (congrFun equal x).mpr h

private def directedIn (table : EdgeTable V) (current : List V) (x y : V) : Bool :=
  table.directed x y && decide (y ∈ current)

private def bidirectedIn (table : EdgeTable V) (current : List V) (x y : V) : Bool :=
  decide (x ∈ current) && (decide (y ∈ current) && (table.bidirected x y || table.bidirected y x))

private theorem walk_directedIn (table : EdgeTable V) (current : List V) (x y : V) :
    Walk (fun x y => directedIn table current x y = true) x y ↔ Walk (arrow table.graph (asSet current)) x y := by
  have agrees (a b : V) : directedIn table current a b = true ↔ arrow table.graph (asSet current) a b := by
    simp [directedIn, EdgeTable.graph, arrow]
  exact ⟨fun h => h.lift (fun {a b} e => (agrees a b).mp e),
    fun h => h.lift (fun {a b} e => (agrees a b).mpr e)⟩

private theorem walk_bidirectedIn (table : EdgeTable V) (current : List V) (x y : V) :
    Walk (fun x y => bidirectedIn table current x y = true) x y ↔ Walk (biEdge table.graph (asSet current)) x y := by
  have agrees (a b : V) : bidirectedIn table current a b = true ↔ biEdge table.graph (asSet current) a b := by
    simp [bidirectedIn, EdgeTable.graph, biEdge]
  exact ⟨fun h => h.lift (fun {a b} e => (agrees a b).mp e),
    fun h => h.lift (fun {a b} e => (agrees a b).mpr e)⟩

/-- Retain exactly the vertices ancestral to some target in this random set. -/
def ancestorList (table : EdgeTable V) (vertices current target : List V) : List V :=
  current.filter fun x => target.any fun y => reachable vertices (directedIn table current) x y

/-- Restrict the random set to the root's bidirected district. -/
def componentList (table : EdgeTable V) (vertices current : List V) (root : V) : List V :=
  current.filter fun x => reachable vertices (bidirectedIn table current) root x

theorem ancestorList_correct (table : EdgeTable V) (vertices : List V) (covers : ∀ x, x ∈ vertices)
    (current target : List V) :
    asSet (ancestorList table vertices current target) = ancestors table.graph (asSet current) (asSet target) := by
  funext x
  apply propext
  simp only [asSet, ancestorList, List.mem_filter, List.any_eq_true, ancestors]
  constructor
  · rintro ⟨inside, y, requested, reachableY⟩
    exact ⟨inside, y, requested, (walk_directedIn table current x y).mp
      ((reachable_eq_true_iff vertices covers _ x y).mp reachableY)⟩
  · rintro ⟨inside, y, requested, path⟩
    exact ⟨inside, y, requested, (reachable_eq_true_iff vertices covers _ x y).mpr
      ((walk_directedIn table current x y).mpr path)⟩

theorem componentList_correct (table : EdgeTable V) (vertices : List V) (covers : ∀ x, x ∈ vertices)
    (current : List V) (root : V) :
    asSet (componentList table vertices current root) = component table.graph (asSet current) root := by
  funext x
  apply propext
  simp only [asSet, componentList, List.mem_filter, component]
  exact and_congr_right fun _ =>
    (reachable_eq_true_iff vertices covers _ root x).trans (walk_bidirectedIn table current root x)

private theorem descend_shortens (table : EdgeTable V) (vertices current target : List V) (root : V)
    (strict : sameVertices (ancestorList table vertices current target) current ≠ true) :
    (componentList table vertices (ancestorList table vertices current target) root).length < current.length := by
  have ancestorsSubset : (ancestorList table vertices current target).Sublist current := List.filter_sublist
  have smaller : (ancestorList table vertices current target).length < current.length := by
    apply Nat.lt_of_le_of_ne ancestorsSubset.length_le
    intro equal
    have same := ancestorsSubset.eq_of_length equal
    exact strict ((sameVertices_eq_true_iff _ _).mpr (congrArg asSet same))
  have componentSubset : (componentList table vertices (ancestorList table vertices current target) root).Sublist
      (ancestorList table vertices current target) := List.filter_sublist
  exact componentSubset.length_le.trans_lt smaller

/-- Follow the ancestor/district recursion, with decreasing vertex count. -/
def iterate (table : EdgeTable V) (vertices target : List V) (root : V) (current : List V) : Bool :=
  let ancestor := ancestorList table vertices current target
  if sameVertices ancestor target = true then true
  else if _stable : sameVertices ancestor current = true then false
  else iterate table vertices target root (componentList table vertices ancestor root)
termination_by current.length
decreasing_by exact descend_shortens table vertices current target root _stable

private theorem iterate_matches_trace (table : EdgeTable V) (vertices : List V) (covers : ∀ x, x ∈ vertices)
    (target : List V) (root : V) (current : List V) :
    ∃ reductions, FromDistrict table.graph (asSet target) root (asSet current)
      (iterate table vertices target root current) reductions := by
  rw [iterate]
  let ancestor := ancestorList table vertices current target
  have ancestorEq : asSet ancestor = ancestors table.graph (asSet current) (asSet target) :=
    ancestorList_correct table vertices covers current target
  split
  · rename_i yes
    exact ⟨0, .accepts (ancestorEq.symm.trans ((sameVertices_eq_true_iff _ _).mp yes))⟩
  · rename_i no
    have notTarget : ancestors table.graph (asSet current) (asSet target) ≠ asSet target :=
      fun same => no ((sameVertices_eq_true_iff _ _).mpr (ancestorEq.trans same))
    split
    · rename_i stays
      have same : ancestors table.graph (asSet current) (asSet target) = asSet current :=
        ancestorEq.symm.trans ((sameVertices_eq_true_iff _ _).mp stays)
      exact ⟨0, .rejects same (fun equal => notTarget (same.trans equal))⟩
    · rename_i shrinks
      have notCurrent : ancestors table.graph (asSet current) (asSet target) ≠ asSet current :=
        fun same => shrinks ((sameVertices_eq_true_iff _ _).mpr (ancestorEq.trans same))
      obtain ⟨n, later⟩ := iterate_matches_trace table vertices covers target root
        (componentList table vertices ancestor root)
      have componentEq := componentList_correct table vertices covers ancestor root
      rw [ancestorEq] at componentEq
      exact ⟨n + 1, .descends notTarget notCurrent (componentEq ▸ later)⟩
termination_by current.length
decreasing_by exact descend_shortens table vertices current target root ‹sameVertices _ _ ≠ true›

omit [DecidableEq V] in

private theorem component_self_iff {G : Graph V} {target : Vertices V} {root : V} (inside : target root) :
    component G target root = target ↔ District G target target := by
  constructor
  · intro same
    exact ⟨root, inside, fun x => Iff.of_eq (congrFun same.symm x)⟩
  · rintro ⟨other, _, members⟩
    have back : Walk (biEdge G target) root other := ((members root).mp inside).2.reverse (by
      intro _ _ e
      exact ⟨e.2.1, e.1, e.2.2.symm⟩)
    funext x
    exact propext ⟨And.left, fun h => ⟨h, back.trans ((members x).mp h).2⟩⟩

private def valid (table : EdgeTable V) (vertices source target : List V) (root : V) : Bool :=
  target.all (fun x => decide (x ∈ source)) && sameVertices (componentList table vertices target root) target

private theorem valid_iff (table : EdgeTable V) (vertices : List V) (covers : ∀ x, x ∈ vertices)
    (source target : List V) (root : V) (inside : root ∈ target) :
    valid table vertices source target root = true ↔
      (∀ x ∈ target, x ∈ source) ∧ District table.graph (asSet target) (asSet target) := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, sameVertices_eq_true_iff,
    componentList_correct table vertices covers target root, component_self_iff inside]

/-- Decide intrinsic membership by running Identify on a finite input. -/
def identify (table : EdgeTable V) (vertices source : List V) : List V → Bool
  | [] => false
  | root :: tail =>
      let target := root :: tail
      if valid table vertices source target root = true then
        iterate table vertices target root (componentList table vertices source root)
      else false

/-- Every eligible connected input has the paper's Identify trace with
exactly the Boolean program's answer. -/
theorem identify_has_trace (table : EdgeTable V) (vertices : List V) (covers : ∀ x, x ∈ vertices)
    (source target : List V) (eligible : ∀ x ∈ target, x ∈ source)
    (connected : District table.graph (asSet target) (asSet target)) :
    ∃ reductions, Run table.graph (asSet source) (asSet target) (identify table vertices source target) reductions := by
  cases target with
  | nil =>
    obtain ⟨root, inside, _⟩ := connected
    exact (List.not_mem_nil inside).elim
  | cons root tail =>
    have inside : root ∈ root :: tail := List.mem_cons_self
    have validTarget := (valid_iff table vertices covers source (root :: tail) root inside).mpr ⟨eligible, connected⟩
    rw [identify, ite_eq_left validTarget]
    obtain ⟨reductions, trace⟩ := iterate_matches_trace table vertices covers (root :: tail) root
      (componentList table vertices source root)
    have initial := componentList_correct table vertices covers source root
    exact ⟨reductions, root, inside, initial ▸ trace⟩

/-- The Boolean algorithm agrees with intrinsic membership, including when
its target is empty, disconnected, or partly omitted from the experiment. -/
theorem identify_eq_true_iff_intrinsic (table : EdgeTable V) (vertices : List V) (covers : ∀ x, x ∈ vertices)
    (rank : V → Nat) (increases : ∀ ⦃x y⦄, table.graph.directed x y → rank x < rank y)
    (source target : List V) :
    identify table vertices source target = true ↔ Intrinsic table.graph (asSet source) (asSet target) := by
  have intrinsic_eligible (intrinsic : Intrinsic table.graph (asSet source) (asSet target)) :
      ∀ x ∈ target, x ∈ source := intrinsic_subset_initial intrinsic
  have intrinsic_connected (intrinsic : Intrinsic table.graph (asSet source) (asSet target)) :
      District table.graph (asSet target) (asSet target) := by
    obtain ⟨_, _, _, district⟩ := intrinsic
    exact district_induces_district district
  cases target with
  | nil =>
    constructor
    · intro impossible
      contradiction
    · intro intrinsic
      obtain ⟨_, present, _⟩ := intrinsic_connected intrinsic
      exact (List.not_mem_nil present).elim
  | cons root tail =>
    have inside : root ∈ root :: tail := List.mem_cons_self
    have validSpecification := valid_iff table vertices covers source (root :: tail) root inside
    by_cases yes : valid table vertices source (root :: tail) root = true
    · obtain ⟨eligible, connected⟩ := validSpecification.mp yes
      obtain ⟨_, trace⟩ := identify_has_trace table vertices covers source (root :: tail) eligible connected
      exact trace_succeeds_iff_intrinsic eligible connected rank increases vertices covers trace
    · rw [identify, ite_eq_right yes]
      constructor
      · intro impossible
        contradiction
      · intro intrinsic
        exact (yes (validSpecification.mpr ⟨intrinsic_eligible intrinsic, intrinsic_connected intrinsic⟩)).elim

#print axioms identify_has_trace
#print axioms identify_eq_true_iff_intrinsic

end CtfLean.ExecutableIdentify
