import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ContainedMAGColliderSegments
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.InvisibleMAGBow
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelPrefixPc
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.InvariantDiscriminatingPrefix

/-! No-selection projection lifts every MAG arrowhead to an inducing
segment with the same arrowhead. An inducing path into the source of
a projected arrow forces its invisibility (Zhang 2008, Lemma 9). -/

namespace CtfLean.PAGInducingVisibility

open BowDownward LatentProjection MaximalProjectionCompletion MAGMarkExtension
open InducedMAG ContainedMAGColliderSegments ProjectionMConnection
open InvisibleMAGBow LEGMarkSelection MSeparation LEGMarkEquivalence
open LoyalMAGCompletion PAGVisibleColliderTransfer InvariantDiscriminatingPrefix

variable {V : Type} {source mag : Diagram V}

private theorem collider_walk_weaken {old new : V → Prop} {x y : V} {a b : Bool} {middle : List V}
    (path : ColliderWalk source old x a y b middle) (lift : ∀ v, old v → new v) :
    ColliderWalk source new x a y b middle := by
  induction path with
  | single edge => exact .single edge
  | prepend edge held _ ih => exact .prepend edge (lift _ held) ih

private theorem path_is_walk {ok : V → Prop} {x y : V} {a b : Bool} {middle : List V}
    (path : ColliderPath source ok x a y b middle) : ColliderWalk source ok x a y b middle := by
  induction path with
  | single _ edge => exact .single edge
  | prepend _ _ _ edge retained _ ih => exact .prepend edge retained ih

private theorem segment_of_projected_path {x y : V} {a b : Bool} {middle : List V}
    (path : ColliderPath source (EndpointAncestor source x y) x a y b middle) :
    InducingSegment source (fun _ => True) x a y b :=
  ⟨middle, collider_walk_weaken (path_is_walk path) (fun _ h => ⟨trivial, h⟩)⟩

theorem inducingSegment_reverse {retained : V → Prop} {x y : V} {a b : Bool}
    (segment : InducingSegment source retained x a y b) :
    InducingSegment source retained y b x a := by
  obtain ⟨middle, walk⟩ := segment
  exact ⟨middle.reverse, collider_walk_weaken walk.reverse (fun _ h => ⟨h.1, h.2.elim Or.inr Or.inl⟩)⟩

private theorem head_excludes_ancestry (magValid : BaseMAG mag) {x y : V} {a b : Bool}
    (edge : markedEdge mag x a y b) (head : a = true) :
    ¬ Ancestor mag.directed x y := by
  subst a
  rcases edge with ⟨impossible, _, _⟩ | ⟨_, _, back⟩ | ⟨_, _, spouse⟩
  · cases impossible
  · exact magValid.acyclic _ _ back
  · exact (magValid.ancestral _ _ spouse).1

private theorem marked_reverse {x y : V} {a b : Bool} (edge : markedEdge mag x a y b) :
    markedEdge mag y b x a := by
  rcases edge with ⟨rfl, rfl, forward⟩ | ⟨rfl, rfl, backward⟩ | ⟨rfl, rfl, spouses⟩
  · exact .inr (.inl ⟨rfl, rfl, forward⟩)
  · exact .inl ⟨rfl, rfl, backward⟩
  · exact .inr (.inr ⟨rfl, rfl, spouses.elim Or.inr Or.inl⟩)

private theorem marked_adjacency {x y : V} {a b : Bool} (edge : markedEdge mag x a y b) :
    GraphAdj mag x y := by
  rcases edge with ⟨_, _, forward⟩ | ⟨_, _, backward⟩ | ⟨_, _, spouses⟩
  · exact .inl forward
  · exact .inr (.inl backward)
  · exact .inr (.inr spouses)

theorem projected_edge_has_inducing_segment (magValid : BaseMAG mag)
    (acyclic : Acyclic source) (projects : ProjectsTo source mag) {x y : V} {a b : Bool}
    (edge : markedEdge mag x a y b) :
    ∃ first last, InducingSegment source (fun _ => True) x first y last ∧
      (a = true → first = true) ∧ (b = true → last = true) := by
  obtain ⟨first, last, _, path⟩ := (projects.adjacency x y).mpr (marked_adjacency edge)
  have segment := segment_of_projected_path path
  have ancestries := projection_ancestry_iff acyclic projects
  refine ⟨first, last, segment, ?_, ?_⟩
  · intro head
    cases first with
    | true => rfl
    | false =>
      exact (head_excludes_ancestry magValid edge head
        ((ancestries x y).mp (directed_ancestry_of_raw_tail acyclic segment))).elim
  · intro head
    cases last with
    | true => rfl
    | false =>
      exact (head_excludes_ancestry magValid (marked_reverse edge) head
        ((ancestries y x).mp (directed_ancestry_of_raw_tail acyclic (inducingSegment_reverse segment)))).elim

private theorem local_segment_to_global_walk {s t x y : V} {a b : Bool}
    (localSegment : InducingSegment source (fun _ => True) x a y b)
    (left : EndpointAncestor source s t x) (right : EndpointAncestor source s t y) :
    ∃ middle, ColliderWalk source (EndpointAncestor source s t) x a y b middle := by
  obtain ⟨_, walk⟩ := localSegment
  have transport {u v : V} (first : Ancestor source.directed u v) (last : EndpointAncestor source s t v) :
      EndpointAncestor source s t u :=
    last.elim (fun p => .inl (ancestor_trans first p)) (fun p => .inr (ancestor_trans first p))
  exact ⟨_, collider_walk_weaken walk
    (fun _ h => h.2.elim (fun p => transport p left) (fun p => transport p right))⟩

private theorem lift_global_collider_path (magValid : BaseMAG mag)
    (acyclic : Acyclic source) (projects : ProjectsTo source mag)
    {goalLeft goalRight : V} {ok : V → Prop} {d a : V} {l r : Bool} {middle : List V}
    (route : ColliderPath mag ok d l a r middle) (global : ∀ v, ok v → EndpointAncestor source goalLeft goalRight v)
    (left : EndpointAncestor source goalLeft goalRight d) (right : EndpointAncestor source goalLeft goalRight a) :
    ∃ first last interior,
      ColliderWalk source (EndpointAncestor source goalLeft goalRight) d first a last interior ∧
      (l = true → first = true) ∧ (r = true → last = true) := by
  induction route with
  | single _ edge =>
    obtain ⟨first, last, localSegment, keepFirst, keepLast⟩ := projected_edge_has_inducing_segment magValid acyclic projects edge
    obtain ⟨middle, walk⟩ := local_segment_to_global_walk localSegment left right
    exact ⟨first, last, middle, walk, keepFirst, keepLast⟩
  | prepend _ _ _ next atNext _ ih =>
    have nextGlobal := global _ atNext
    obtain ⟨first, endFirst, localSegment, keepFirst, keepMid⟩ :=
      projected_edge_has_inducing_segment magValid acyclic projects next
    obtain ⟨front, initial⟩ := local_segment_to_global_walk localSegment left nextGlobal
    obtain ⟨startRest, last, back, suffix, keepNext, keepLast⟩ := ih nextGlobal right
    have startsIn : startRest = true := keepNext rfl
    subst startRest
    exact ⟨first, last, _, initial.join (keepMid rfl) nextGlobal suffix, keepFirst, keepLast⟩

/-- Zhang (JMLR 9, 2008), Lemma 9: a projected arrow with an actual
inducing segment into its source is invisible in the full MAG. The
visibility witness is unrestricted by any induced set. -/
theorem projected_arrow_is_invisible_of_inducing_head (magValid : BaseMAG mag)
    (acyclic : Acyclic source) (projects : ProjectsTo source mag) {a b : V} {final : Bool}
    (arrow : mag.directed a b) (segment : InducingSegment source (fun _ => True) a true b final) :
    InvisibleDirectedEdge mag a b := by
  refine ⟨arrow, ?_⟩
  intro d distinct _ _ witness
  have reachesA : Ancestor source.directed a b := ((projects.directed a b).mpr arrow).2
  have insideParents (p : V) (parent : mag.directed p b) : EndpointAncestor source d b p :=
    .inr ((projects.directed p b).mpr parent).2
  obtain ⟨first, arrival, _, prefixWalk, _, keepEnd⟩ :=
    lift_global_collider_path magValid acyclic projects witness insideParents (.inl (.refl _)) (.inr reachesA)
  obtain ⟨_, tail⟩ := local_segment_to_global_walk (s := d) (t := b) segment (.inr reachesA) (.inr (.refl _))
  obtain ⟨first', last', short, path, _, _⟩ :=
    simplify_collider_walk (prefixWalk.join (keepEnd rfl) (.inr reachesA) tail) distinct
  exact (projects.adjacency d b).mp ⟨first', last', short, path⟩

private theorem parent_collider_walk_of_mixed {g : Diagram V} {d a b : V} {l r : Bool} {middle : List V}
    (walk : MixedWalk g (ParentCollider g b) d l a r middle) :
    ColliderWalk g (fun x => g.directed x b) d l a r middle := by
  induction walk with
  | edge edge => exact .single edge
  | prepend edge turn _ ih =>
    obtain ⟨rfl, rfl, parent⟩ := turn
    exact .prepend edge parent ih

/-- Invisibility established in a single compatible MAG rules out an
original-PAG visibility witness, whose incidences are invariant. -/
theorem MAG_invisible_excludes_original_visibility {reference : Diagram V}
    (refValid : BaseMAG reference) (magValid : BaseMAG mag)
    (equiv : MarkovEquivalent reference mag) {a b : V}
    (invisible : InvisibleDirectedEdge mag a b) : ¬ InvariantVisibility reference a b := by
  rintro ⟨_, d, middle, simple, absent, route⟩
  have noTarget : d ≠ b := by
    intro equal
    exact (List.nodup_cons.mp simple).1 (List.mem_append.mpr (.inr (by simp [equal])))
  have noSource : d ≠ a := by
    intro equal
    exact (List.nodup_cons.mp simple).1 (List.mem_append.mpr (.inr (by simp [equal])))
  obtain ⟨_, lifted, _⟩ := route.mixed_parent_route mag magValid equiv
  obtain ⟨first, endMark, short, actual, _, requestsEnd⟩ :=
    simplify_collider_walk (parent_collider_walk_of_mixed lifted) noSource
  have atEnd : endMark = true := requestsEnd rfl
  exact absent ((equivalent_same_skeleton refValid magValid equiv d b).mpr
    (invisible.2 d noTarget first short (atEnd ▸ actual)))

#print axioms projected_edge_has_inducing_segment
#print axioms projected_arrow_is_invisible_of_inducing_head
#print axioms MAG_invisible_excludes_original_visibility

end CtfLean.PAGInducingVisibility
