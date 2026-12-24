import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.OrderedMAGTriples

/-! Shortest ancestry witnesses and their transfer after the first edge,
as used in Ali–Richardson–Spirtes (2009), Lemma 3.26 and Corollary 3.27. -/

namespace CtfLean.ShortestDirectedRoutes

open BowDownward LatentProjection MSeparation MaximalProjectionCompletion
open LEGMarkEquivalence OrderedMAGTriples

variable {V : Type} {g h : Diagram V}

/-- Store the vertices after the source, including the final vertex
when the route is nonempty. A zero-length route ends at its source. -/
inductive DirectedRoute (r : Rel V) : V → List V → V → Prop
  | here (x : V) : DirectedRoute r x [] x
  | step : r x y → DirectedRoute r y rest z → DirectedRoute r x (y :: rest) z

theorem DirectedRoute.ancestor {r : Rel V} {s t : V} {after : List V}
    (route : DirectedRoute r s after t) : Ancestor r s t := by
  induction route with
  | here x => exact .refl x
  | step edge _ ih => exact ancestor_trans (.tail (.refl _) edge) ih

private theorem DirectedRoute.append_last {r : Rel V} {s t z : V} {after : List V}
    (route : DirectedRoute r s after t) (edge : r t z) : DirectedRoute r s (after ++ [z]) z := by
  induction route with
  | here x => exact .step edge (.here z)
  | step head _ ih => exact .step head (ih edge)

theorem Ancestor.has_directed_route {r : Rel V} {s t : V} (ancestor : Ancestor r s t) :
    ∃ after, DirectedRoute r s after t := by
  induction ancestor with
  | refl => exact ⟨[], .here _⟩
  | tail _ edge ih =>
    obtain ⟨after, path⟩ := ih
    exact ⟨after ++ [_], path.append_last edge⟩

structure ShortestTo (g : Diagram V) (condition : V → Prop) (s : V) (after : List V) (t : V) : Prop where
  route : DirectedRoute g.directed s after t
  target : condition t
  minimum : ∀ other last, DirectedRoute g.directed s other last → condition last →
    after.length ≤ other.length

theorem nat_minimum {accepts : Nat → Prop} (existsValue : ∃ n, accepts n) :
    ∃ n, accepts n ∧ ∀ other, accepts other → n ≤ other := by
  classical
  obtain ⟨k, supported⟩ := existsValue
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases someEarlier : ∃ j, j < k ∧ accepts j
    · obtain ⟨j, below, allowed⟩ := someEarlier
      exact ih j below allowed
    · exact ⟨k, supported, fun j allowed =>
        Nat.le_of_not_gt (fun earlier => someEarlier ⟨j, earlier, allowed⟩)⟩

theorem shortest_directed_route_exists (condition : V → Prop) {s : V}
    (someAncestor : AncestorOfCondition g condition s) :
    ∃ after t, ShortestTo g condition s after t := by
  let accepts (n : Nat) := ∃ (after : List V) (t : V),
    DirectedRoute g.directed s after t ∧ condition t ∧ after.length = n
  obtain ⟨vertex, inCondition, reaches⟩ := someAncestor
  obtain ⟨route, directed⟩ := Ancestor.has_directed_route reaches
  have someLength : ∃ n, accepts n := ⟨route.length, route, vertex, directed, inCondition, rfl⟩
  obtain ⟨n, ⟨after, last, path, destination, len⟩, least⟩ := nat_minimum someLength
  refine ⟨after, last, ⟨path, destination, ?_⟩⟩
  intro future stop directed conditionStop
  rw [len]
  exact least future.length ⟨future, stop, directed, conditionStop, rfl⟩

private theorem tail_shortest {condition : V → Prop} {s y t : V} {rest : List V}
    (short : ShortestTo g condition s (y :: rest) t) (first : g.directed s y)
    (suffix : DirectedRoute g.directed y rest t) :
    ShortestTo g condition y rest t := by
  refine ⟨suffix, short.target, ?_⟩
  intro other last route destination
  have longer := short.minimum (y :: other) last (.step first route) destination
  exact Nat.le_of_succ_le_succ longer

private theorem adjacent_ancestor_arrow (mag : BaseMAG g) {s t : V}
    (adjacent : GraphAdj g s t) (reachable : Ancestor g.directed s t) : g.directed s t := by
  rcases adjacent with direct | reverse | spouse
  · exact direct
  · exact (mag.acyclic t s reverse reachable).elim
  · exact ((mag.ancestral s t spouse).1 reachable).elim

private theorem two_arrows_no_chord (mag : BaseMAG g) {condition : V → Prop}
    {s y z t : V} {after : List V} (short : ShortestTo g condition s (y :: z :: after) t)
    (first : g.directed s y) (second : g.directed y z) (rest : DirectedRoute g.directed z after t) :
    ¬ GraphAdj g s z := by
  intro adjacent
  have reachable : Ancestor g.directed s z := .tail (.tail (.refl s) first) second
  have shortcut := adjacent_ancestor_arrow mag adjacent reachable
  have tooLong := short.minimum (z :: after) t (.step shortcut rest) short.target
  simp only [List.length_cons] at tooLong
  omega

def NoTwoStepChord (g : Diagram V) (s : V) (after : List V) : Prop :=
  match after with
  | [] => True
  | [_] => True
  | y :: z :: rest => ¬ GraphAdj g s z ∧ NoTwoStepChord g y (z :: rest)

theorem shortest_directed_route_unshielded (mag : BaseMAG g) {condition : V → Prop}
    {s t : V} {after : List V} (short : ShortestTo g condition s after t) :
    NoTwoStepChord g s after := by
  have directed := short.route
  induction directed with
  | here _ => trivial
  | @step s y rest t first later ih =>
    cases later with
    | here _ => trivial
    | step second remaining =>
      exact ⟨two_arrows_no_chord mag short first second remaining,
        ih (tail_shortest short first (.step second remaining))⟩

private theorem head_contradicts_arrow (mag : BaseMAG g) {s t : V}
    (directed : g.directed s t) (head : HeadInto g t s) : False := by
  rcases head with reverse | spouses
  · exact mag.acyclic s t directed (.tail (.refl t) reverse)
  · exact (mag.ancestral t s spouses).2 (.tail (.refl s) directed)

private theorem directed_from_adjacency_and_noncollider {x y z : V}
    (adj : GraphAdj h y z) (firstHead : HeadInto h x y) (notCollider : ¬ TripleCollider h x y z) :
    h.directed y z := by
  rcases adj with direct | backwards | spouses
  · exact direct
  · exact (notCollider ⟨firstHead, .inl backwards⟩).elim
  · exact (notCollider ⟨firstHead, .inr (spouses.elim Or.inr Or.inl)⟩).elim

private theorem transfer_unshielded_directed_tail (old : BaseMAG g)
    (skeleton : ∀ x y, GraphAdj g x y ↔ GraphAdj h x y)
    (sameUnshielded : ∀ x y z, UnshieldedCollider g x y z ↔ UnshieldedCollider h x y z)
    {s y t : V} {rest : List V} (oldFirst : g.directed s y) (newFirst : h.directed s y)
    (oldTail : DirectedRoute g.directed y rest t) (unshielded : NoTwoStepChord g s (y :: rest)) :
    DirectedRoute h.directed s (y :: rest) t := by
  induction oldTail generalizing s with
  | here _ => exact .step newFirst (.here _)
  | @step y z rest t second _ ih =>
    have absent : ¬ GraphAdj h s z := fun e => unshielded.1 ((skeleton s z).mpr e)
    have different : s ≠ z := fun eq => old.acyclic y z second
      (eq ▸ .tail (.refl s) oldFirst)
    have noNewCollider : ¬ TripleCollider h s y z := fun collider =>
      have inherited := (sameUnshielded s y z).mpr ⟨different, absent, collider⟩
      head_contradicts_arrow old second inherited.2.2.2
    have newSecond := directed_from_adjacency_and_noncollider ((skeleton y z).mp (.inl second))
      (.inl newFirst) noNewCollider
    exact .step newFirst (ih second newSecond unshielded.2)

/-- The induction in Corollary 3.27 after the first edge. The first edge
is the separate condition supplied by Lemma 3.25. -/
theorem shortest_directed_route_transfer_after_first (old : BaseMAG g)
    (skeleton : ∀ x y, GraphAdj g x y ↔ GraphAdj h x y)
    (sameUnshielded : ∀ x y z, UnshieldedCollider g x y z ↔ UnshieldedCollider h x y z)
    {condition : V → Prop} {s y t : V} {rest : List V}
    (short : ShortestTo g condition s (y :: rest) t) (firstInNew : h.directed s y) :
    DirectedRoute h.directed s (y :: rest) t := by
  cases short.route with
  | step first later =>
    exact transfer_unshielded_directed_tail old skeleton sameUnshielded first firstInNew
      later (shortest_directed_route_unshielded old short)

/-- Start the directed transfer at a collider using either of the ordered
noncolliders from Lemma 3.25. The adjacent path collider has already been
transported, so it supplies the head at the source of this route. -/
theorem shortest_directed_route_transfer_with_ordered_start (old : BaseMAG g)
    (skeleton : ∀ x y, GraphAdj g x y ↔ GraphAdj h x y)
    (sameUnshielded : ∀ x y z, UnshieldedCollider g x y z ↔ UnshieldedCollider h x y z)
    (orderStatus : ∀ n x y z, OrderedAtMost g n x y z →
      (TripleCollider g x y z ↔ TripleCollider h x y z))
    {condition : V → Prop} {x s y t : V} {rest : List V} {n : Nat}
    (short : ShortestTo g condition s (y :: rest) t)
    (attachedHead : HeadInto h x s) (orderedStart : OrderedAtMost g n x s y) :
    DirectedRoute h.directed s (y :: rest) t := by
  have firstInOld : g.directed s y := by
    cases short.route with
    | step first _ => exact first
  have notCollider : ¬ TripleCollider h x s y := fun collider =>
    head_contradicts_arrow old firstInOld ((orderStatus n x s y orderedStart).mpr collider).2
  have firstInNew := directed_from_adjacency_and_noncollider ((skeleton s y).mp (.inl firstInOld))
    attachedHead notCollider
  exact shortest_directed_route_transfer_after_first old skeleton sameUnshielded short firstInNew

#print axioms shortest_directed_route_exists
#print axioms shortest_directed_route_unshielded
#print axioms shortest_directed_route_transfer_with_ordered_start

end CtfLean.ShortestDirectedRoutes
