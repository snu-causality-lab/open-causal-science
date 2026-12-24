import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.InvariantMarkBalance

/-! A maximal ancestral completion that preserves all old arrows, drops
only arrowheads, and retains invariant heads is Markov equivalent. -/

namespace CtfLean.LoyalMarkEquivalence

open BowDownward LatentProjection MSeparation MActiveWalks MaximalProjectionCompletion FiniteExogenous
open LEGMarkSelection LEGMarkSchedule LEGMarkEquivalence DiscriminatingPathTransfer OrderedMAGTriples
open InvariantMarkBalance LoyalMAGCompletion InvariantOrderedColliders InvariantUnshieldedColliders
open OrderedActivePathTransfer ClosestActivePaths ClosestPathActivation MinimalPathOrdered
open CircleComponentOrientation

variable {V : Type} {g h : Diagram V}

private theorem step_adjacency {graph : Diagram V} {x y : V} {i j : Bool}
    (step : markedEdge graph x i y j) : GraphAdj graph x y := by
  rcases step with ⟨_, _, direct⟩ | ⟨_, _, reverse⟩ | ⟨_, _, pairs⟩
  · exact .inl direct
  · exact .inr (.inl reverse)
  · exact .inr (.inr pairs)

private theorem choose_edge_marks {graph : Diagram V} {x y : V} (edge : GraphAdj graph x y) :
    ∃ i j, markedEdge graph x i y j := by
  rcases edge with direct | reverse | bidir
  · exact ⟨false, true, .inl ⟨rfl, rfl, direct⟩⟩
  · exact ⟨true, false, .inr (.inl ⟨rfl, rfl, reverse⟩)⟩
  · exact ⟨true, true, .inr (.inr ⟨rfl, rfl, bidir⟩)⟩

private theorem heads_unique {graph : Diagram V} {x y : V} {i j : Bool}
    (mag : BaseMAG graph) (edge : markedEdge graph x i y j) : j = true ↔ HeadInto graph x y := by
  rcases edge with ⟨rfl, rfl, directed⟩ | ⟨rfl, rfl, backward⟩ | ⟨rfl, rfl, pair⟩
  · exact ⟨fun _ => .inl directed, fun _ => rfl⟩
  · exact ⟨fun impossible => Bool.noConfusion impossible, fun clash => False.elim (by
      rcases clash with directs | spouse
      · exact mag.acyclic y x backward (.tail (.refl _) directs)
      · exact (mag.ancestral x y spouse).2 (.tail (.refl _) backward))⟩
  · exact ⟨fun _ => .inr pair, fun _ => rfl⟩

private theorem departure_head_iff {graph : Diagram V} {x y : V} {i j : Bool} {inside : List V}
    {allowed : V → Bool → Bool → Prop} (mag : BaseMAG graph)
    (route : MixedWalk graph allowed x i y j inside) :
    i = true ↔ HeadInto graph (inside.headD y) x := by
  cases route with
  | edge marks => exact heads_unique mag (ScoredActiveSplices.flip_marked_edge marks)
  | prepend marks _ _ => exact heads_unique mag (ScoredActiveSplices.flip_marked_edge marks)

private theorem marked_collider_route {allowed : V → Bool → Bool → Prop}
    (mag : BaseMAG h) (sameSkeleton : ∀ x y, GraphAdj g x y ↔ GraphAdj h x y)
    {s t : V} {i j : Bool} {inside : List V} (route : MixedWalk g allowed s i t j inside)
    (colliders : Triples (TripleCollider h) s inside t) :
    ∃ k l, MixedWalk h (ColliderAt (fun _ => True)) s k t l inside := by
  induction route with
  | edge marks =>
    obtain ⟨k, l, step⟩ := choose_edge_marks ((sameSkeleton _ _).mp (step_adjacency marks))
    exact ⟨k, l, .edge step⟩
  | prepend edge _ _ ih =>
    obtain ⟨k, enter, first⟩ := choose_edge_marks ((sameSkeleton _ _).mp (step_adjacency edge))
    obtain ⟨leave, l, suffix⟩ := ih colliders.2
    exact ⟨k, l, .prepend first ⟨(heads_unique mag first).mpr colliders.1.1,
      (departure_head_iff mag suffix).mpr colliders.1.2, trivial⟩ suffix⟩

private theorem parents_extend_path {s p b t : V} {earlier : List V}
    (mag : BaseMAG h) (sameSkeleton : ∀ x y, GraphAdj g x y ↔ GraphAdj h x y)
    (sameColliders : Triples (TripleCollider h) s (earlier ++ [p]) b)
    (path : Discriminates g s p b t earlier)
    (allParents : ∀ q ∈ earlier ++ [p], h.directed q t) :
    Discriminates h s p b t earlier := by
  obtain ⟨_, _, actual⟩ := path.route
  obtain ⟨k, l, transported⟩ := marked_collider_route mag sameSkeleton actual sameColliders
  have route := transported.mapInterior (fun q has i j marked =>
    (⟨marked.1, marked.2.1, allParents q has⟩ : ParentCollider h t q i j))
  exact ⟨path.simple, fun e => path.nonadjacent ((sameSkeleton s t).mpr e),
    ⟨k, l, route⟩, (sameSkeleton b t).mp path.final⟩

private theorem every_original_parent {graph : Diagram V} {s p b t q : V} {earlier : List V}
    (path : Discriminates graph s p b t earlier) (member : q ∈ earlier ++ [p]) :
    graph.directed q t :=
  ReciprocalDiscriminatingPaths.discriminating_interior_parent path member

private theorem triple_prefix {test : V → V → V → Prop} {s q c : V} {prior later : List V}
    (all : Triples test s (prior ++ q :: later) c) : Triples test s prior q := by
  induction prior generalizing s with
  | nil => trivial
  | cons x rest ih =>
    have equal : (rest ++ q :: later).headD c = rest.headD q := by cases rest <;> rfl
    exact ⟨equal ▸ all.1, ih all.2⟩

private theorem short_simple {s q c t : V} {prior later : List V}
    (whole : (s :: ((prior ++ q :: later) ++ [c,t])).Nodup) :
    (s :: (prior ++ [q,t])).Nodup := by
  apply List.Sublist.nodup _ whole
  apply List.Sublist.cons_cons
  rw [List.append_assoc]
  apply List.Sublist.append (List.Sublist.refl prior)
  apply List.Sublist.cons_cons
  exact ((List.Sublist.refl [t]).cons c).trans (List.sublist_append_right later [c,t])

private theorem as_snoc {xs : List V} (has : xs ≠ []) : ∃ earlier final, xs = earlier ++ [final] := by
  induction xs with
  | nil => exact (has rfl).elim
  | cons x more ih =>
    by_cases empty : more = []
    · subst more
      exact ⟨[], x, rfl⟩
    · obtain ⟨before, last, form⟩ := ih empty
      exact ⟨x :: before, last, congrArg (List.cons x) form⟩

private theorem final_head {graph : Diagram V} (mag : BaseMAG graph)
    {allowed : V → Bool → Bool → Prop} {s q prev : V} {i j : Bool} {earlier : List V}
    (route : MixedWalk graph allowed s i q j (earlier ++ [prev])) :
    j = true ↔ HeadInto graph prev q := by
  induction earlier generalizing s i with
  | nil =>
    cases route with
    | prepend _ _ tail => cases tail with | edge step => exact heads_unique mag step
  | cons _ _ ih =>
    cases route with
    | prepend _ _ tail => exact ih tail

private theorem missing_head_implies_arrow {graph : Diagram V} {q t : V}
    (present : GraphAdj graph q t) (absent : ¬ HeadInto graph t q) :
    graph.directed q t := by
  rcases present with directed | reverse | spouses
  · exact directed
  · exact (absent (.inl reverse)).elim
  · exact (absent (.inr (spouses.elim Or.inr Or.inl))).elim

private theorem old_directed_rules_out_head {graph : Diagram V} (mag : BaseMAG graph)
    {q t : V} (parent : graph.directed q t) : ¬ HeadInto graph t q := by
  intro conflicts
  rcases conflicts with back | spouses
  · exact mag.acyclic q t parent (.tail (.refl t) back)
  · exact (mag.ancestral t q spouses).2 (.tail (.refl q) parent)

private theorem reverse_parent_routes_preserved (oldMAG : BaseMAG g) (newMAG : BaseMAG h)
    (sameSkeleton : ∀ x y, GraphAdj g x y ↔ GraphAdj h x y)
    (keepsInvariant : ∀ x y, InvariantHead g x y → HeadInto h x y)
    {s p b t : V} {earlier : List V} {level : Nat}
    (path : Discriminates h s p b t earlier)
    (originalOrders : Triples (fun x y z => OrderedAtMost g level x y z ∧ TripleCollider g x y z)
      s (earlier ++ [p]) b) :
    ∀ q ∈ earlier ++ [p], g.directed q t := by
  obtain ⟨i, j, laterRoute⟩ := path.route
  obtain ⟨start, finish, oldRoute⟩ := marked_collider_route oldMAG
    (fun x y => (sameSkeleton x y).symm) laterRoute (Triples.imp (fun _ _ _ h => h.2) originalOrders)
  have initialNoEdge : ¬ GraphAdj g s t := fun e => path.nonadjacent ((sameSkeleton s t).mp e)
  have byLength (k : Nat) : ∀ (prior : List V) (q : V) (later : List V),
      prior.length = k → earlier ++ [p] = prior ++ q :: later → g.directed q t := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro prior q later count shape
      have wasParent := every_original_parent path (shape.symm ▸ List.mem_append_right _ List.mem_cons_self)
      have appearsHere : GraphAdj g q t := (sameSkeleton q t).mpr (.inl wasParent)
      have someSimple : (s :: (prior ++ [q,t])).Nodup := by
        apply short_simple (c := b) (later := later)
        rw [← shape]
        simpa only [List.append_assoc, List.singleton_append] using path.simple
      obtain ⟨a, o, before, ⟨rfl, _, _⟩, _⟩ := MixedWalk.splitAt prior later (shape ▸ oldRoute)
      apply missing_head_implies_arrow appearsHere
      intro contrary
      by_cases empty : prior = []
      · subst prior
        have firstHead : HeadInto g s q := by
          cases before with | edge step => exact (heads_unique oldMAG step).mp rfl
        have separate : s ≠ t := fun same =>
          (List.nodup_cons.mp someSimple).1 (List.mem_cons_of_mem _ (List.mem_singleton.mpr same))
        have fixed := (unshielded_collider_heads_invariant oldMAG
          ⟨separate, initialNoEdge, firstHead, contrary⟩).2
        exact old_directed_rules_out_head newMAG wasParent (keepsInvariant t q fixed)
      · have earlierParents : ∀ x ∈ prior, g.directed x t := by
          intro x member
          obtain ⟨front, back, cut⟩ := List.append_of_mem member
          have smaller : front.length < k := by
            rw [← count, cut, List.length_append, List.length_cons]
            omega
          exact ih front.length smaller front x (back ++ q :: later) rfl
            (by simpa only [cut, List.append_assoc, List.cons_append] using shape)
        have parentPrefix : MixedWalk g (ParentCollider g t) s start q true prior := by
          apply before.mapInterior
          intro x present i j marked
          exact ⟨marked.1, marked.2.1, earlierParents x present⟩
        have initialOrders : Triples (fun x y z => OrderedAtMost g level x y z ∧ TripleCollider g x y z)
            s prior q := triple_prefix (shape ▸ originalOrders)
        obtain ⟨front, last, form⟩ := as_snoc empty
        subst prior
        have simple : (s :: (front ++ [last,q,t])).Nodup := by
          simpa only [List.append_assoc, List.singleton_append] using someSimple
        have oldDiscrimination : Discriminates g s last q t front :=
          ⟨simple, initialNoEdge, ⟨start, true, parentPrefix⟩, appearsHere⟩
        have witnessOrder : OrderedAtMost g (level + 1) last q t :=
          .inr ⟨s, last, t, front, .inl ⟨rfl, rfl⟩, oldDiscrimination, initialOrders⟩
        have lastHead := (final_head oldMAG before).mp rfl
        have fixed := (ordered_collider_heads_invariant oldMAG
          ⟨⟨lastHead, contrary⟩, level + 1, witnessOrder⟩).2
        exact old_directed_rules_out_head newMAG wasParent (keepsInvariant t q fixed)
  intro q member
  obtain ⟨prior, later, form⟩ := List.append_of_mem member
  exact byLength prior.length prior q later rfl form

private theorem order_agrees_after_loyal_marks (oldMAG : BaseMAG g) (newMAG : BaseMAG h)
    (sameSkeleton : ∀ x y, GraphAdj g x y ↔ GraphAdj h x y)
    (keepsArrows : Subrel g.directed h.directed)
    (keepsInvariant : ∀ x y, InvariantHead g x y → HeadInto h x y)
    (onlyDropsHeads : ∀ x y, HeadInto h x y → HeadInto g x y)
    (level : Nat) : ∀ x y z,
    (OrderedAtMost g level x y z ↔ OrderedAtMost h level x y z) ∧
    (OrderedAtMost g level x y z → (TripleCollider g x y z ↔ TripleCollider h x y z)) := by
  have sameForOrdered (n : Nat) (x y z : V) (order : OrderedAtMost g n x y z) :
      TripleCollider g x y z ↔ TripleCollider h x y z := by
    constructor
    · intro collider
      have fixed := ordered_collider_heads_invariant oldMAG ⟨collider, n, order⟩
      exact ⟨keepsInvariant x y fixed.1, keepsInvariant z y fixed.2⟩
    · intro collider
      exact ⟨onlyDropsHeads x y collider.1, onlyDropsHeads z y collider.2⟩
  induction level with
  | zero =>
    intro x y z
    refine ⟨?_, sameForOrdered 0 x y z⟩
    change (GraphAdj g x y ∧ GraphAdj g y z ∧ x ≠ z ∧ ¬ GraphAdj g x z) ↔
      (GraphAdj h x y ∧ GraphAdj h y z ∧ x ≠ z ∧ ¬ GraphAdj h x z)
    exact and_congr (sameSkeleton x y) (and_congr (sameSkeleton y z)
      (and_congr Iff.rfl (not_congr (sameSkeleton x z))))
  | succ n ih =>
    intro x y z
    refine ⟨?_, sameForOrdered (n + 1) x y z⟩
    constructor
    · intro oldOrder
      rcases oldOrder with previous | ⟨s, p, t, earlier, orient, path, prior⟩
      · exact .inl ((ih x y z).1.mp previous)
      · have moved := Triples.imp (fun a c d ordered => ⟨(ih a c d).1.mp ordered.1,
            ((ih a c d).2 ordered.1).mp ordered.2⟩ :
            ∀ a c d, OrderedAtMost g n a c d ∧ TripleCollider g a c d →
              OrderedAtMost h n a c d ∧ TripleCollider h a c d) prior
        have transported := parents_extend_path newMAG sameSkeleton (Triples.imp (fun _ _ _ e => e.2) moved)
          path (fun q present => keepsArrows (every_original_parent path present))
        exact .inr ⟨s, p, t, earlier, orient, transported, moved⟩
    · intro newOrder
      rcases newOrder with previous | ⟨s, p, t, earlier, orient, path, prior⟩
      · exact .inl ((ih x y z).1.mpr previous)
      · have moved := Triples.imp (fun a c d ordered => ⟨(ih a c d).1.mpr ordered.1,
            ⟨onlyDropsHeads a c ordered.2.1, onlyDropsHeads d c ordered.2.2⟩⟩ :
            ∀ a c d, OrderedAtMost h n a c d ∧ TripleCollider h a c d →
              OrderedAtMost g n a c d ∧ TripleCollider g a c d) prior
        have parents := reverse_parent_routes_preserved oldMAG newMAG sameSkeleton keepsInvariant path moved
        have transported := parents_extend_path oldMAG (fun a b => (sameSkeleton a b).symm)
          (Triples.imp (fun _ _ _ e => e.2) moved) path parents
        exact .inr ⟨s, p, t, earlier, orient, transported, moved⟩

theorem loyal_mark_extension_is_equivalent (oldMAG : BaseMAG g) (newMAG : BaseMAG h)
    (sameSkeleton : ∀ x y, GraphAdj g x y ↔ GraphAdj h x y)
    (keepsArrows : Subrel g.directed h.directed)
    (keepsInvariant : ∀ x y, InvariantHead g x y → HeadInto h x y)
    (onlyDropsHeads : ∀ x y, HeadInto h x y → HeadInto g x y) :
    MarkovEquivalent g h := by
  have statuses n := order_agrees_after_loyal_marks oldMAG newMAG sameSkeleton keepsArrows
    keepsInvariant onlyDropsHeads n
  have sameUnshielded (x y z : V) : UnshieldedCollider g x y z ↔ UnshieldedCollider h x y z := by
    constructor
    · intro collider
      have fixed := unshielded_collider_heads_invariant oldMAG collider
      exact ⟨collider.1, fun e => collider.2.1 ((sameSkeleton x z).mpr e),
        keepsInvariant x y fixed.1, keepsInvariant z y fixed.2⟩
    · intro collider
      exact ⟨collider.1, fun e => collider.2.1 ((sameSkeleton x z).mp e),
        onlyDropsHeads x y collider.2.2.1, onlyDropsHeads z y collider.2.2.2⟩
  have lifts (a b : Diagram V) (old : BaseMAG a) (new : BaseMAG b)
      (skeleton : ∀ x y, GraphAdj a x y ↔ GraphAdj b x y)
      (unshielded : ∀ x y z, UnshieldedCollider a x y z ↔ UnshieldedCollider b x y z)
      (order : ∀ n x y z, OrderedAtMost a n x y z → (TripleCollider a x y z ↔ TripleCollider b x y z))
      {s t : V} {condition : V → Prop} (original : MConnected a condition s t) :
      MConnected b condition s t := by
    obtain ⟨i, j, inside, score, closest⟩ := closest_active_exists original
    have ord := minimal_active_path_triples_have_order old closest.minimal
    have opens := closest_path_colliders_have_ordered_activation a old condition s i t j inside score closest
    obtain ⟨k, l, actual⟩ :=
      ordered_active_walk_transport old new skeleton unshielded order closest.path.active ord opens
    exact ⟨k, l, inside, actual, closest.simple⟩
  intro s t condition _ _ _
  exact ⟨lifts g h oldMAG newMAG sameSkeleton sameUnshielded (fun n x y z => (statuses n x y z).2),
    lifts h g newMAG oldMAG (fun x y => (sameSkeleton x y).symm) (fun x y z => (sameUnshielded x y z).symm)
      (fun n x y z bound => ((statuses n x y z).2 ((statuses n x y z).1.mpr bound)).symm)⟩

theorem loyal_completed_MAG_equivalent (baseMAG : BaseMAG g) (circleMAG : BaseMAG h)
    (pure : ∀ x y, ¬ h.bidirected x y)
    (circleSkeleton : ∀ x y, GraphAdj (circleSubdiagram g) x y ↔ GraphAdj h x y)
    (keepsCircles : Subrel (circleSubdiagram g).directed h.directed)
    (completedMAG : BaseMAG (completeWith g h)) : MarkovEquivalent g (completeWith g h) :=
  loyal_mark_extension_is_equivalent baseMAG completedMAG
    (completed_marks_keep_skeleton pure circleSkeleton) (complete_preserves_directed_edges baseMAG keepsCircles)
    (fun _ _ => completed_marks_keep_invariant_head baseMAG)
    (fun _ _ => loyal_circle_completion_drops_heads baseMAG circleMAG.acyclic keepsCircles)

/-- The graph-validity part of Zhang's completion for a circle orientation
that retains the original directed edges. Markov equivalence is a theorem
once this premise is available. -/
def LoyalCircleCompletionIsMAG (base : Diagram V) : Prop :=
  ∀ orientation : Diagram V, BaseMAG orientation →
    (∀ x y, ¬ orientation.bidirected x y) →
    (∀ x y, GraphAdj (circleSubdiagram base) x y ↔ GraphAdj orientation x y) →
    (∀ x y z, ¬ UnshieldedCollider orientation x y z) →
    Subrel (circleSubdiagram base).directed orientation.directed →
    BaseMAG (completeWith base orientation)

theorem loyal_MAG_exists_of_balance_and_graph_validity (oldMAG : BaseMAG g)
    (finite : Enumerated V) (balance : InvariantHeadBalance g)
    (graphValidity : LoyalCircleCompletionIsMAG g) :
    ∃ leg, LoyalEquivalent g leg := by
  have acyclic : Acyclic (circleSubdiagram g) := by
    intro x y direct returnRoute
    exact oldMAG.acyclic x y direct.1
      (ancestor_mono (r := (circleSubdiagram g).directed) (fun {_ _} e => e.1) returnRoute)
  have ancestral (x y : V) (pair : Spouses (circleSubdiagram g) x y) :
      ¬ Ancestor (circleSubdiagram g).directed x y ∧ ¬ Ancestor (circleSubdiagram g).directed y x := by
    have old := oldMAG.ancestral x y (pair.imp And.left And.left)
    exact ⟨fun p => old.1 (ancestor_mono (r := (circleSubdiagram g).directed) (fun {_ _} e => e.1) p),
      fun p => old.2 (ancestor_mono (r := (circleSubdiagram g).directed) (fun {_ _} e => e.1) p)⟩
  obtain ⟨orientation, circleMAG, pure, skeleton, retains, colliderFree⟩ :=
    collider_free_DAG_extension finite (circleSubdiagram g) acyclic ancestral
      (circle_collider_free_of_balance oldMAG balance)
  have completedMAG := graphValidity orientation circleMAG pure skeleton colliderFree retains
  have equivalent := loyal_completed_MAG_equivalent oldMAG circleMAG pure skeleton retains completedMAG
  exact ⟨completeWith g orientation, completedMAG, equivalent,
    complete_preserves_directed_edges oldMAG retains, fun _ _ => complete_spouses_are_invariant⟩

#print axioms loyal_mark_extension_is_equivalent
#print axioms loyal_completed_MAG_equivalent
#print axioms loyal_MAG_exists_of_balance_and_graph_validity

end CtfLean.LoyalMarkEquivalence
