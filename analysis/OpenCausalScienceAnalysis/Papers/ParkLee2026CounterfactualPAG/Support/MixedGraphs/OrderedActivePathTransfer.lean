import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ClosestActivePaths

/-! Transfer of a marked active path once its ordered triples and the
initial steps of its collider ancestry routes have been supplied. -/

namespace CtfLean.OrderedActivePathTransfer

open BowDownward LatentProjection MSeparation
open LEGMarkEquivalence DiscriminatingPathTransfer OrderedMAGTriples
open ShortestDirectedRoutes ClosestActivePaths

variable {V : Type} {g h : Diagram V} {condition : V → Prop}

private theorem splice_symm {x y : V} {i j : Bool} (edge : markedEdge g x i y j) :
    markedEdge g y j x i := by
  rcases edge with ⟨rfl, rfl, direct⟩ | ⟨rfl, rfl, reverse⟩ | ⟨rfl, rfl, spouses⟩
  · exact .inr (.inl ⟨rfl, rfl, direct⟩)
  · exact .inl ⟨rfl, rfl, reverse⟩
  · exact .inr (.inr ⟨rfl, rfl, spouses.elim Or.inr Or.inl⟩)

private theorem marks_imply_adjacency {x y : V} {i j : Bool}
    (edge : markedEdge g x i y j) : GraphAdj g x y := by
  rcases edge with ⟨_, _, direct⟩ | ⟨_, _, reverse⟩ | ⟨_, _, spouses⟩
  · exact .inl direct
  · exact .inr (.inl reverse)
  · exact .inr (.inr spouses)

private theorem adjacency_gives_marks {x y : V} (adjacent : GraphAdj h x y) :
    ∃ i j, markedEdge h x i y j := by
  rcases adjacent with direct | reverse | spouses
  · exact ⟨false, true, .inl ⟨rfl, rfl, direct⟩⟩
  · exact ⟨true, false, .inr (.inl ⟨rfl, rfl, reverse⟩)⟩
  · exact ⟨true, true, .inr (.inr ⟨rfl, rfl, spouses⟩)⟩

private theorem arrives_head_iff (mag : BaseMAG g) {x y : V} {i j : Bool}
    (edge : markedEdge g x i y j) : j = true ↔ HeadInto g x y := by
  rcases edge with ⟨rfl, rfl, direct⟩ | ⟨rfl, rfl, reverse⟩ | ⟨rfl, rfl, spouses⟩
  · exact ⟨fun _ => .inl direct, fun _ => rfl⟩
  · exact ⟨fun impossible => Bool.noConfusion impossible, fun head => False.elim (by
      rcases head with direct | spouses
      · exact mag.acyclic y x reverse (.tail (.refl x) direct)
      · exact (mag.ancestral x y spouses).2 (.tail (.refl y) reverse))⟩
  · exact ⟨fun _ => .inr spouses, fun _ => rfl⟩

private theorem walk_first_head_iff (mag : BaseMAG g) {ok : V → Bool → Bool → Prop}
    {x y : V} {i j : Bool} {inside : List V} (path : MixedWalk g ok x i y j inside) :
    i = true ↔ HeadInto g (inside.headD y) x := by
  cases path with
  | edge actual => exact arrives_head_iff mag (splice_symm actual)
  | prepend actual _ _ => exact arrives_head_iff mag (splice_symm actual)

private theorem turn_collider_iff (mag : BaseMAG g) {ok : V → Bool → Bool → Prop}
    {x y z : V} {i incoming outgoing j : Bool} {rest : List V}
    (before : markedEdge g x i y incoming) (after : MixedWalk g ok y outgoing z j rest) :
    (incoming = true ∧ outgoing = true) ↔ TripleCollider g x y (rest.headD z) :=
  and_congr (arrives_head_iff mag before) (walk_first_head_iff mag after)

/-- Lemma 3.25's two possible initial triples for one collider on the
closest path. At a conditioned collider the directed route is empty. -/
def HasOrderedActivation (g : Diagram V) (condition : V → Prop) (left x right : V) : Prop :=
  condition x ∨
    ∃ first rest target n, ShortestTo g condition x (first :: rest) target ∧
      (OrderedAtMost g n left x first ∨ OrderedAtMost g n right x first)

theorem ordered_active_walk_transport (old : BaseMAG g) (new : BaseMAG h)
    (skeleton : ∀ x y, GraphAdj g x y ↔ GraphAdj h x y)
    (sameUnshielded : ∀ x y z, UnshieldedCollider g x y z ↔ UnshieldedCollider h x y z)
    (orderStatus : ∀ n x y z, OrderedAtMost g n x y z →
      (TripleCollider g x y z ↔ TripleCollider h x y z))
    {s t : V} {i j : Bool} {inside : List V}
    (path : MixedWalk g (ActiveAt g condition) s i t j inside)
    (ordered : Triples (fun x y z => ∃ n, OrderedAtMost g n x y z) s inside t)
    (opens : Triples (fun x y z => TripleCollider g x y z → HasOrderedActivation g condition x y z)
      s inside t) :
    ∃ i' j', MixedWalk h (ActiveAt h condition) s i' t j' inside := by
  induction path with
  | edge direct =>
    obtain ⟨i', j', placed⟩ := adjacency_gives_marks ((skeleton _ _).mp (marks_imply_adjacency direct))
    exact ⟨i', j', .edge placed⟩
  | @prepend x y stop i incoming outgoing j rest direct active suffix ih =>
    obtain ⟨newIn, atY, placed⟩ := adjacency_gives_marks
      ((skeleton _ _).mp (marks_imply_adjacency direct))
    obtain ⟨depY, atStop, later⟩ := ih ordered.2 opens.2
    obtain ⟨n, order⟩ := ordered.1
    have oldMarks := turn_collider_iff old direct suffix
    have newMarks := turn_collider_iff new placed later
    have sameStatus := orderStatus n x y (rest.headD stop) order
    refine ⟨newIn, atStop, .prepend placed ?_ later⟩
    constructor
    · intro bothHeads
      obtain ⟨left, right⟩ := newMarks.mp bothHeads
      have wasCollider := sameStatus.mpr ⟨left, right⟩
      rcases opens.1 wasCollider with inCondition | ⟨first, route, target, level, moment, init⟩
      · exact ⟨y, inCondition, .refl y⟩
      · have newRoute : DirectedRoute h.directed y (first :: route) target := by
          rcases init with fromLeft | fromRight
          · exact shortest_directed_route_transfer_with_ordered_start old skeleton sameUnshielded
              orderStatus moment left fromLeft
          · exact shortest_directed_route_transfer_with_ordered_start old skeleton sameUnshielded
              orderStatus moment right fromRight
        exact ⟨target, moment.target, newRoute.ancestor⟩
    · intro missing
      apply active.2
      exact fun before => missing (newMarks.mpr (sameStatus.mp (oldMarks.mp before)))

/-- Lemma 3.21 as used on a closest, hence minimal, m-connecting path. -/
def ClosestPathTriplesHaveOrder (V : Type) : Prop :=
  ∀ (g : Diagram V), BaseMAG g → ∀ (condition : V → Prop) s i t j inside cost,
    ClosestActive g condition s i t j inside cost →
    Triples (fun x y z => ∃ n, OrderedAtMost g n x y z) s inside t

/-- Lemma 3.25 for the shortest witness from each unconditioned collider. -/
def ClosestPathCollidersHaveOrderedActivation (V : Type) : Prop :=
  ∀ (g : Diagram V), BaseMAG g → ∀ (condition : V → Prop) s i t j inside cost,
    ClosestActive g condition s i t j inside cost →
    Triples (fun x y z => TripleCollider g x y z → HasOrderedActivation g condition x y z)
      s inside t

/-- The common-discriminating-path criterion reduces to two facts about
closest paths. The relevant closest paths, finite orders, and ancestry
transfers are constructed in Lean. -/
theorem common_discriminating_paths_sufficient_given_closest_path_orders
    (pathOrders : ClosestPathTriplesHaveOrder V)
    (activationOrders : ClosestPathCollidersHaveOrderedActivation V) :
    CommonDiscriminatingPathCriterion V := by
  intro g h old new skeleton unshielded common
  have direction (g h : Diagram V) (old : BaseMAG g) (new : BaseMAG h)
      (skeleton : ∀ x y, GraphAdj g x y ↔ GraphAdj h x y)
      (unshielded : ∀ x y z, UnshieldedCollider g x y z ↔ UnshieldedCollider h x y z)
      (common : AgreesOnDiscriminatedTriples g h) (s t : V) (condition : V → Prop)
      (sourceConnection : MConnected g condition s t) : MConnected h condition s t := by
    obtain ⟨i, j, inside, cost, closest⟩ := closest_active_exists sourceConnection
    have statuses n x y z := (bounded_order_agreement old new skeleton unshielded common n x y z).2
    have ordered := pathOrders g old condition s i t j inside cost closest
    have opens := activationOrders g old condition s i t j inside cost closest
    obtain ⟨newI, newJ, transferred⟩ := ordered_active_walk_transport old new skeleton unshielded
      statuses closest.path.active ordered opens
    exact ⟨newI, newJ, inside, transferred, closest.simple⟩
  intro s t condition _ _ _
  exact ⟨direction g h old new skeleton unshielded common s t condition,
    direction h g new old (fun x y => (skeleton x y).symm)
      (fun x y z => (unshielded x y z).symm)
      (fun x p c y earlier newPath oldPath => (common x p c y earlier oldPath newPath).symm)
      s t condition⟩

#print axioms ordered_active_walk_transport
#print axioms common_discriminating_paths_sufficient_given_closest_path_orders

end CtfLean.OrderedActivePathTransfer
