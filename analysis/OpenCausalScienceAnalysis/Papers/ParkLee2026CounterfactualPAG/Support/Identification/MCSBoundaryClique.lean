import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.MCSChordlessPaths
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ShortestDirectedRoutes

/-! The numbered boundary of each unnumbered component is a clique
throughout maximum-cardinality search. This implies every newly chosen
vertex has a clique of numbered neighbors. -/

namespace CtfLean.MCSBoundaryClique

open MCSChordlessPaths IntrinsicSinks
open scoped List

variable {V : Type}

private inductive Route (adjacent : MCSChordlessPaths.Rel V) (allowed : V → Prop) :
    V → List V → V → Prop
  | single : adjacent x z → Route adjacent allowed x [] z
  | prepend : adjacent x y → allowed y → Route adjacent allowed y middle z →
      Route adjacent allowed x (y :: middle) z

private theorem Route.allowedInside {adjacent : MCSChordlessPaths.Rel V} {allowed : V → Prop}
    {x z : V} {middle : List V} (path : Route adjacent allowed x middle z) :
    ∀ y ∈ middle, allowed y := by
  induction path with
  | single _ => exact fun _ absent => (List.not_mem_nil absent).elim
  | prepend _ first _ ih =>
    intro y here
    exact (List.mem_cons.mp here).elim (fun same => same.symm ▸ first) (ih y)

private theorem Route.suffix {adjacent : MCSChordlessPaths.Rel V} {allowed : V → Prop}
    {x z : V} {middle : List V} (path : Route adjacent allowed x middle z)
    {p : V} (listed : p ∈ middle) :
    ∃ rest, rest.length < middle.length ∧ Route adjacent allowed p rest z := by
  induction path with
  | single _ => exact (List.not_mem_nil listed).elim
  | prepend _ _ tail ih =>
    rcases List.mem_cons.mp listed with rfl | inside
    · exact ⟨_, Nat.lt_succ_self _, tail⟩
    · obtain ⟨rest, smaller, route⟩ := ih inside
      exact ⟨rest, Nat.lt_trans smaller (Nat.lt_succ_self _), route⟩

private theorem Route.appendEdge {adjacent : MCSChordlessPaths.Rel V} {allowed : V → Prop}
    {x y z : V} {middle : List V} (path : Route adjacent allowed x middle y)
    (keeps : allowed y) (next : adjacent y z) : Route adjacent allowed x (middle ++ [y]) z := by
  induction path with
  | single step => exact .prepend step keeps (.single next)
  | prepend step valid _ ih => exact .prepend step valid (ih keeps next)

private theorem chordless_of_shortest {adjacent : MCSChordlessPaths.Rel V}
    {allowed : V → Prop} {x z : V} {middle : List V}
    (path : Route adjacent allowed x middle z) (different : x ≠ z) (terminalExcluded : ¬ allowed z)
    (shortest : ∀ alternative, Route adjacent allowed x alternative z → middle.length ≤ alternative.length) :
    Chordless adjacent x middle z := by
  induction path with
  | single edge => exact .single edge
  | @prepend first next interior last step valid tail ih =>
    have avoidsFinal : ¬ adjacent first last := by
      intro chord
      have wrong := shortest [] (.single chord)
      simp at wrong
    have noChord (p : V) (listed : p ∈ interior) : first ≠ p ∧ ¬ adjacent first p := by
      obtain ⟨rest, shorter, suffix⟩ := tail.suffix listed
      constructor
      · intro same
        subst p
        have wrong := shortest rest suffix
        exact (Nat.not_lt_of_ge wrong (Nat.lt_trans shorter (Nat.lt_succ_self _))).elim
      · intro shortcut
        have wrong := shortest (p :: rest) (.prepend shortcut (tail.allowedInside p listed) suffix)
        exact (Nat.not_lt_of_ge wrong (Nat.succ_lt_succ shorter)).elim
    have smallestTail (alternative) (candidate : Route adjacent allowed next alternative last) :
        interior.length ≤ alternative.length :=
      Nat.le_of_succ_le_succ (shortest (next :: alternative) (.prepend step valid candidate))
    have headsDifferent : next ≠ last := fun same => terminalExcluded (same ▸ valid)
    exact .prepend step different avoidsFinal noChord (ih headsDifferent terminalExcluded smallestTail)

private theorem shortest_connector {adjacent : MCSChordlessPaths.Rel V}
    {allowed : V → Prop} {x z : V} (different : x ≠ z) (excluded : ¬ allowed z)
    (someRoute : ∃ inside, Route adjacent allowed x inside z) :
    ∃ inside, Chordless adjacent x inside z ∧ ∀ y ∈ inside, allowed y := by
  let possible (n : Nat) := ∃ inside, Route adjacent allowed x inside z ∧ inside.length = n
  obtain ⟨any, route⟩ := someRoute
  have somewhere : ∃ n, possible n := ⟨any.length, any, route, rfl⟩
  obtain ⟨m, ⟨inside, best, length⟩, minimal⟩ := ShortestDirectedRoutes.nat_minimum somewhere
  refine ⟨inside, chordless_of_shortest best different excluded ?_, best.allowedInside⟩
  intro candidate rest
  rw [length]
  exact minimal candidate.length ⟨candidate, rest, rfl⟩

def RemainingEdge (adjacent : V → V → Bool) (picked : List V) (x y : V) : Prop :=
  adjacent x y = true ∧ x ∉ picked ∧ y ∉ picked

def Boundary (adjacent : V → V → Bool) (picked : List V) (center member : V) : Prop :=
  member ∈ picked ∧ ∃ endpoint, Walk (RemainingEdge adjacent picked) center endpoint ∧
    endpoint ∉ picked ∧ adjacent endpoint member = true

def BoundaryClique (adjacent : V → V → Bool) (picked : List V) : Prop :=
  ∀ v, v ∉ picked → ∀ x y, x ≠ y →
    Boundary adjacent picked v x → Boundary adjacent picked v y → adjacent x y = true

theorem empty_boundary_clique (adjacent : V → V → Bool) : BoundaryClique adjacent [] := by
  intro _ _ _ _ _ foremost _
  exact (List.not_mem_nil foremost.1).elim

private theorem route_to_boundary {adjacent : V → V → Bool} {picked : List V} {x y s : V}
    (reach : Walk (RemainingEdge adjacent picked) x y) (last : adjacent y s = true) :
    ∃ middle, Route (fun a b => adjacent a b = true) (fun u => u ∉ picked) x middle s := by
  induction reach generalizing s with
  | refl => exact ⟨[], .single last⟩
  | tail _ edge ih =>
    obtain ⟨middle, original⟩ := ih edge.1
    exact ⟨_, original.appendEdge edge.2.2 last⟩

private theorem filter_sublist_when {p q : V → Bool} (l : List V)
    (included : ∀ v ∈ l, p v = true → q v = true) : l.filter p <+ l.filter q := by
  induction l with
  | nil => exact .slnil
  | cons x rest ih =>
    have tail := ih (fun v e => included v (List.mem_cons_of_mem _ e))
    cases hs : p x with
    | true =>
      have ht := included x List.mem_cons_self hs
      simpa only [List.filter_cons, hs, ht, ite_true] using List.Sublist.cons_cons x tail
    | false =>
      cases ht : q x with
      | true => simpa only [List.filter_cons, hs, ht, ite_true, Bool.false_eq_true, ite_false] using
          List.Sublist.cons x tail
      | false => simpa only [List.filter_cons, hs, ht, Bool.false_eq_true, ite_false] using tail

/-- A maximum-score candidate touches every numbered vertex on the
boundary of its own connected remaining component. -/
theorem chosen_touches_own_boundary {adjacent : V → V → Bool}
    (ranked : ColliderFreeRank (fun a b => adjacent a b = true))
    (symm : ∀ {x y}, adjacent x y = true → adjacent y x = true)
    {picked : List V} (previous : BoundaryClique adjacent picked)
    {chosen : V} (fresh : chosen ∉ picked)
    (largest : ∀ u, u ∉ picked →
      (picked.filter (adjacent u)).length ≤ (picked.filter (adjacent chosen)).length)
    {member : V} (boundary : Boundary adjacent picked chosen member) : adjacent chosen member = true := by
  classical
  by_cases directly : adjacent chosen member = true
  · exact directly
  obtain ⟨visited, endpoint, reach, endpointFresh, enters⟩ := boundary
  have differ : chosen ≠ member := fun same => fresh (same.symm ▸ visited)
  obtain ⟨inside, route, unfinished⟩ := shortest_connector differ (fun missing => missing visited)
    (route_to_boundary reach enters)
  have notSingle : inside ≠ [] := by
    intro noInside
    subst inside
    cases route with
    | single edge => exact directly edge
  obtain ⟨late, deep, toMember⟩ := (last_neighbor route).resolve_left notSingle
  have allPrevious (old : V) (oldVisited : old ∈ picked) (touches : adjacent chosen old = true) :
      adjacent late old = true := by
    have different : old ≠ member := fun same => directly (same ▸ touches)
    have oldBoundary : Boundary adjacent picked chosen old :=
      ⟨oldVisited, chosen, .refl _, fresh, touches⟩
    have pair := previous chosen fresh old member different oldBoundary ⟨visited, endpoint, reach, endpointFresh, enters⟩
    have outside (u : V) (listed : u ∈ inside) : old ≠ u :=
      fun same => unfinished u listed (same ▸ oldVisited)
    exact symm (outside_neighbor_of_endpoints ranked symm route (symm touches) pair outside late deep)
  have subset := filter_sublist_when picked allPrevious
  have same := subset.eq_of_length_le (largest late (unfinished late deep))
  have inLate : member ∈ picked.filter (adjacent late) := List.mem_filter.mpr ⟨visited, toMember⟩
  have inChosen : member ∈ picked.filter (adjacent chosen) := same.symm ▸ inLate
  exact (directly (List.mem_filter.mp inChosen).2).elim

private theorem walk_reversed {adjacent : V → V → Bool} {picked : List V}
    (symm : ∀ {x y}, adjacent x y = true → adjacent y x = true)
    {x y : V} (walk : Walk (RemainingEdge adjacent picked) x y) :
    Walk (RemainingEdge adjacent picked) y x := by
  induction walk with
  | refl => exact .refl _
  | tail _ last ih =>
    exact (Walk.tail (.refl _) ⟨symm last.1, last.2.2, last.2.1⟩).trans ih

private theorem remaining_before_numbering {adjacent : V → V → Bool} {picked : List V} {chosen x y : V}
    (walk : Walk (RemainingEdge adjacent (chosen :: picked)) x y) :
    Walk (RemainingEdge adjacent picked) x y :=
  walk.lift (fun {_ _} e => ⟨e.1, fun absent => e.2.1 (List.mem_cons_of_mem _ absent),
    fun absent => e.2.2 (List.mem_cons_of_mem _ absent)⟩)

private theorem old_boundary {adjacent : V → V → Bool} {picked : List V} {chosen center member : V}
    (now : Boundary adjacent (chosen :: picked) center member) (earlier : member ∈ picked) :
    Boundary adjacent picked center member := by
  obtain ⟨_, vertex, path, fresh, last⟩ := now
  exact ⟨earlier, vertex, remaining_before_numbering path, fun old => fresh (List.mem_cons_of_mem _ old), last⟩

/-- Numbering any maximum-cardinality choice preserves the clique
boundary of each remaining component. -/
theorem boundary_clique_after_choice {adjacent : V → V → Bool}
    (ranked : ColliderFreeRank (fun a b => adjacent a b = true))
    (symm : ∀ {x y}, adjacent x y = true → adjacent y x = true)
    {picked : List V} (previous : BoundaryClique adjacent picked)
    {chosen : V} (fresh : chosen ∉ picked)
    (largest : ∀ u, u ∉ picked →
      (picked.filter (adjacent u)).length ≤ (picked.filter (adjacent chosen)).length) :
    BoundaryClique adjacent (chosen :: picked) := by
  intro center centerFresh x y different bx by'
  have centerOld : center ∉ picked := fun old => centerFresh (List.mem_cons_of_mem _ old)
  have newNeighbor (newChosen : Boundary adjacent (chosen :: picked) center chosen)
      {old : V} (member : Boundary adjacent (chosen :: picked) center old) (visited : old ∈ picked) :
      adjacent chosen old = true := by
    obtain ⟨_, endpoint, inside, existsEarlier, enters⟩ := newChosen
    have toChosen : Walk (RemainingEdge adjacent picked) center chosen :=
      .tail (remaining_before_numbering inside)
        ⟨enters, fun old => existsEarlier (List.mem_cons_of_mem _ old), fresh⟩
    have fromChosen := walk_reversed symm toChosen
    obtain ⟨_, target, arrives, targetFresh, edge⟩ := old_boundary member visited
    have covers : Boundary adjacent picked chosen old :=
      ⟨visited, target, fromChosen.trans arrives, targetFresh, edge⟩
    exact chosen_touches_own_boundary ranked symm previous fresh largest covers
  rcases List.mem_cons.mp bx.1 with rfl | oldX
  · rcases List.mem_cons.mp by'.1 with rfl | oldY
    · exact (different rfl).elim
    · exact newNeighbor bx by' oldY
  · rcases List.mem_cons.mp by'.1 with rfl | oldY
    · exact symm (newNeighbor by' bx oldX)
    · exact previous center centerOld x y different (old_boundary bx oldX) (old_boundary by' oldY)

theorem previously_numbered_neighbors_are_clique {adjacent : V → V → Bool} {picked : List V}
    (boundary : BoundaryClique adjacent picked) {chosen x y : V} (fresh : chosen ∉ picked)
    (xVisited : x ∈ picked) (yVisited : y ∈ picked) (different : x ≠ y)
    (edgeX : adjacent chosen x = true) (edgeY : adjacent chosen y = true) :
    adjacent x y = true :=
  boundary chosen fresh x y different ⟨xVisited, chosen, .refl _, fresh, edgeX⟩
    ⟨yVisited, chosen, .refl _, fresh, edgeY⟩

#print axioms chosen_touches_own_boundary
#print axioms boundary_clique_after_choice
#print axioms previously_numbered_neighbors_are_clique

end CtfLean.MCSBoundaryClique
