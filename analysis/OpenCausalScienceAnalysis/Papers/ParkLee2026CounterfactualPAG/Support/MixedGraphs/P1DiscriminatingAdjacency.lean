import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.P1DiscriminatingNeighborScan
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.P1OrientationDerivation
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.HeadSaturatedRouteRank

/-! The adjacency argument at the end of Zhang's reversed discriminating
case. A first failure to be adjacent to the old center either orients the
circle or gives a failing head propagation at an earlier parent. -/

namespace CtfLean.P1DiscriminatingAdjacency

open BowDownward LatentProjection MSeparation MActiveWalks MaximalProjectionCompletion
open LEGMarkSelection LEGMarkEquivalence
open LoyalMAGCompletion InvariantMarkBalance InvariantUnshieldedColliders
open InvariantDiscriminatingPrefix InvariantParentFollowing P1OrientationSupport P1OrientationDerivation
open LoyalHeadSaturatedPaths HeadSaturatedSpouseScan P1DiscriminatingNeighborScan

variable {V : Type} {base : Diagram V}

private theorem flipped_adj {g : Diagram V} {x y : V} (adj : GraphAdj g x y) : GraphAdj g y x := by
  rcases adj with direct | reverse | pair
  · exact .inr (.inl direct)
  · exact .inl reverse
  · exact .inr (.inr (pair.elim Or.inr Or.inl))

private theorem tail_has_head {x y : V} (tail : InvariantTail base x y) : InvariantHead base x y :=
  fun g mag same => .inl (tail g mag same)

private theorem unshielded_circle_is_noncollider (mag : BaseMAG base) {x z y : V}
    (xy : x ≠ y) (nonadjacent : ¬ GraphAdj base x y)
    (atZ : CircleAt base z x) (xz : GraphAdj base x z) :
    ∀ member, BaseMAG member → MarkovEquivalent base member →
      ¬ (HeadInto member x z ∧ HeadInto member y z) := by
  obtain ⟨other, otherMAG, same, tail⟩ := circle_can_be_tail mag (flipped_adj xz) atZ
  intro member memberMAG equal heads
  have skeleton := equivalent_same_skeleton mag memberMAG equal
  have coll : UnshieldedCollider member x z y :=
    ⟨xy, fun edge => nonadjacent ((skeleton x y).mpr edge), heads⟩
  have sameClass := MarkovEquivalent.trans (MarkovEquivalent.symm equal) same
  rcases (equivalent_MAG_preserves_unshielded memberMAG otherMAG sameClass coll).2.2.1 with reverse | spouse
  · exact otherMAG.acyclic _ _ tail (.tail (.refl x) reverse)
  · exact (otherMAG.ancestral _ _ spouse).2 (.tail (.refl z) tail)

theorem propagate_adjacency_past_discriminating_parent (mag : BaseMAG base) {r q y z : V}
    (ry : r ≠ y)
    (arrives : InvariantHead base r q)
    (adjQY : GraphAdj base q y) (adjQZ : GraphAdj base q z)
    (adjRZ : GraphAdj base r z) (adjYZ : GraphAdj base y z)
    (circleZ : CircleAt base z y) (noHeadIntoQ : ¬ InvariantHead base z q)
    (parentCase : InvariantTail base q y → CircleAt base q z → InvariantHead base r z) :
    GraphAdj base r y := by
  apply Classical.byContradiction
  intro absent
  have noHeadIntoZ : ¬ InvariantHead base r z := fun head =>
    absent (invariant_head_followed_by_circle_shields mag ry head circleZ (flipped_adj adjYZ))
  have noQT : ¬ InvariantTail base q z := fun tail =>
    noHeadIntoZ (invariant_head_then_tail mag arrives tail adjRZ)
  have noZR : ¬ InvariantTail base z r := fun arrow =>
    noHeadIntoQ (invariant_tail_then_head mag arrow arrives (flipped_adj adjQZ))
  have atZ : CircleAt base z r := ⟨noHeadIntoZ, noZR⟩
  classical
  by_cases headYQ : InvariantHead base y q
  · have origin : UnshieldedCollider base r q y :=
      ⟨ry, absent, arrives base mag (fun _ _ _ _ _ _ => Iff.rfl),
        headYQ base mag (fun _ _ _ _ _ _ => Iff.rfl)⟩
    have fork := HeadDerivedFromLocalRules.fork origin adjRZ adjYZ (flipped_adj adjQZ)
      (unshielded_circle_is_noncollider mag ry absent atZ adjRZ)
    exact noHeadIntoQ (local_rule_derivation_is_sound mag fork)
  · have parent := unshielded_invariant_arrival_forces_first_parent mag ry absent arrives adjQY headYQ
    exact noHeadIntoZ (parentCase parent ⟨noHeadIntoQ, noQT⟩)

/-- If an invariant parent-collider path arrives at y and y is an
invariant spouse of t, a tail y→s would create an inducing path between
the nonadjacent vertices s and t. -/
theorem discriminating_source_cannot_be_child_of_center (mag : BaseMAG base) {s y t : V}
    {before : List V} (initial : InvariantParentColliderPrefix base t s before y)
    (towardT : InvariantHead base y t) (towardY : InvariantHead base t y)
    (different : s ≠ t) (nonadjacent : ¬ GraphAdj base s t) : ¬ InvariantTail base y s := by
  intro returns
  have same : MarkovEquivalent base base := fun _ _ _ _ _ _ => Iff.rfl
  obtain ⟨_, initialWalk, _⟩ := initial.mixed_parent_route base mag same
  have convert {u v : V} {a b : Bool} {inside : List V}
      (path : MixedWalk base (ParentCollider base t) u a v b inside) :
      ColliderWalk base (fun z => Ancestor base.directed z s ∨ Ancestor base.directed z t) u a v b inside := by
    induction path with
    | edge edge => exact .single edge
    | prepend edge collider _ ih =>
      obtain ⟨rfl, rfl, parent⟩ := collider
      exact .prepend edge (.inr (.tail (.refl _) parent)) ih
  have paired : Spouses base y t := by
    rcases towardT base mag same with tail | pair
    · rcases towardY base mag same with reverse | mates
      · exact (mag.acyclic _ _ tail (.tail (.refl t) reverse)).elim
      · exact ((mag.ancestral _ _ mates).2 (.tail (.refl y) tail)).elim
    · exact pair
  have formed := (convert initialWalk).join rfl (.inl (.tail (.refl y) (returns base mag same)))
    (.single (.inr (.inr ⟨rfl, rfl, paired⟩)))
  obtain ⟨a, b, inside, path, _, _⟩ := simplify_collider_walk formed different
  exact nonadjacent (mag.maximal s t ⟨a, b, inside, path⟩)

private theorem spouse_heads {x y : V} (pair : Spouses (headSaturated base) x y) :
    InvariantHead base x y ∧ InvariantHead base y x :=
  pair.elim And.right (fun p => ⟨p.2.2, p.2.1⟩)

private theorem adj_of_head (mag : BaseMAG base) {x y : V} (h : InvariantHead base x y) :
    GraphAdj base x y := (h base mag (fun _ _ _ _ _ _ => Iff.rfl)).elim Or.inl (fun e => .inr (.inr e))

/-- Reversed discriminating support gives P1 provided no earlier
invariant ancestor of the center can be the center of a failing instance.
The supplied initial subpaths are the proper prefixes of that same
discriminating path, with their invariant parent statements. -/
theorem head_propagates_from_reversed_discrimination (mag : BaseMAG base)
    {source first center target circleVertex : V} {after beforeCenter : List V}
    (intoFirst : InvariantHead base source first)
    (spouses : InvariantSpouseRoute base first after center)
    (whole : (source :: first :: (after ++ [circleVertex])).Nodup)
    (full : InvariantParentColliderPrefix base target source beforeCenter center)
    (eachParent : ∀ q ∈ first :: after, q ≠ center →
      ∃ before, InvariantParentColliderPrefix base target source before q ∧ InvariantTail base q target ∧
        (source :: (before ++ [q, circleVertex, target])).Nodup)
    (sourceTarget : source ≠ target) (targetCircle : target ≠ circleVertex)
    (separation : ¬ GraphAdj base source target)
    (intoCenter : InvariantHead base target center) (intoTarget : InvariantHead base center target)
    (adjCircle : GraphAdj base center circleVertex) (circle : CircleAt base center circleVertex)
    (earlierP1 : ∀ r q, r ≠ circleVertex → InvariantTail base q center →
      InvariantHead base r q → CircleAt base q circleVertex → GraphAdj base q circleVertex →
      InvariantHead base r circleVertex) :
    InvariantHead base target circleVertex := by
  apply Classical.byContradiction
  intro notFixed
  have targetAdjacent := invariant_head_followed_by_circle_shields mag targetCircle intoCenter circle adjCircle
  have circleAtTargetEdge : CircleAt base circleVertex target :=
    ⟨notFixed, fun direct => circle.1 (invariant_tail_then_head mag direct intoCenter (flipped_adj adjCircle))⟩
  have noHeads : ∀ q ∈ first :: after, ¬ InvariantHead base circleVertex q := by
    intro q occurs
    by_cases eq : q = center
    · exact eq.symm ▸ circle.1
    · obtain ⟨prior, initial, parent, simple⟩ := eachParent q occurs eq
      exact circle_terminal_forbids_head_into_parent mag initial parent simple separation
        (flipped_adj targetAdjacent) circleAtTargetEdge
  have arrivesAtCircle := invariant_spouse_route_to_circle_has_only_neighbors mag spouses
    (List.nodup_cons.mp whole).2 adjCircle noHeads circle
  have sourceAdjCircle := discriminating_support_source_neighbors_circle mag intoFirst
    spouses whole adjCircle noHeads circle
  have circleAtSourceEdge : CircleAt base circleVertex source :=
    ⟨fun h => separation (invariant_head_followed_by_circle_shields mag sourceTarget h circleAtTargetEdge
        (flipped_adj targetAdjacent)),
      fun directed => noHeads first List.mem_cons_self (invariant_tail_then_head mag directed intoFirst
        (flipped_adj (arrivesAtCircle first List.mem_cons_self)))⟩
  have nonadjSourceCenter : ¬ GraphAdj base source center := by
    intro between
    have different : target ≠ source := sourceTarget.symm
    have nonadjBack : ¬ GraphAdj base target source := fun e => separation (flipped_adj e)
    classical
    by_cases fromSource : InvariantHead base source center
    · have origin : UnshieldedCollider base source center target :=
        ⟨sourceTarget, separation, fromSource base mag (fun _ _ _ _ _ _ => Iff.rfl),
          intoCenter base mag (fun _ _ _ _ _ _ => Iff.rfl)⟩
      have fork := HeadDerivedFromLocalRules.fork origin sourceAdjCircle targetAdjacent (flipped_adj adjCircle)
        (unshielded_circle_is_noncollider mag sourceTarget separation circleAtSourceEdge sourceAdjCircle)
      exact circle.1 (local_rule_derivation_is_sound mag fork)
    · have parent := unshielded_invariant_arrival_forces_first_parent mag different nonadjBack
        intoCenter (flipped_adj between) fromSource
      exact discriminating_source_cannot_be_child_of_center mag full intoTarget intoCenter sourceTarget separation parent
  have sourceCenter : source ≠ center := by
    intro eq
    have seen := HeadSaturatedRouteRank.route_end_mem spouses
    exact (List.nodup_cons.mp whole).1 (eq.symm ▸
      (List.mem_cons.mp seen).elim (fun atFirst => List.mem_cons.mpr (.inl atFirst))
        (fun later => List.mem_cons.mpr (.inr (List.mem_append_left _ later))))
  have circleAtCenterEdge : CircleAt base circleVertex center :=
    ⟨fun h => nonadjSourceCenter (flipped_adj
        (invariant_head_followed_by_circle_shields mag sourceCenter.symm h circleAtSourceEdge
          (flipped_adj sourceAdjCircle))),
      fun h => circle.1 (tail_has_head h)⟩
  have towardCenter {lead : V} {tail : List V} (route : InvariantSpouseRoute base lead tail center)
      (neighbors : ∀ q ∈ lead :: tail, GraphAdj base q circleVertex)
      (excluded : ∀ q ∈ lead :: tail, ¬ InvariantHead base circleVertex q) :
      ∀ q ∈ lead :: tail, q ≠ center → GraphAdj base q center := by
    generalize targetEq : center = stop at route
    induction route with
    | here atEnd =>
      intro q seen diff
      have eq := List.mem_singleton.mp seen
      exact (diff eq).elim
    | @step lead next later stop pair tailRoute ih =>
      subst stop
      intro q seen diff
      rcases List.mem_cons.mp seen with equal | rest
      · subst q
        by_cases nextAtEnd : next = center
        · exact nextAtEnd ▸ adj_of_head mag (spouse_heads pair).1
        · have near := ih
            (fun x seen => neighbors x (List.mem_cons_of_mem _ seen))
            (fun x seen => excluded x (List.mem_cons_of_mem _ seen))
            rfl next List.mem_cons_self nextAtEnd
          have fromLead := (spouse_heads pair).1
          have forward := neighbors lead List.mem_cons_self
          have nextAdj := neighbors next (List.mem_cons_of_mem _ List.mem_cons_self)
          exact propagate_adjacency_past_discriminating_parent mag diff fromLead near nextAdj forward
            adjCircle circleAtCenterEdge (excluded next (List.mem_cons_of_mem _ List.mem_cons_self))
            (fun parent mark => earlierP1 lead next
              (fun eq => by
                subst lead
                rcases forward with arrow | arrow | spouse
                · exact mag.acyclic _ _ arrow (.refl _)
                · exact mag.acyclic _ _ arrow (.refl _)
                · exact (mag.ancestral _ _ spouse).1 (.refl _)) parent fromLead mark nextAdj)
      · exact ih (fun x seen => neighbors x (List.mem_cons_of_mem _ seen))
          (fun x seen => excluded x (List.mem_cons_of_mem _ seen)) rfl q rest diff
  have firstAdj : GraphAdj base source center := by
    by_cases firstAtEnd : first = center
    · exact firstAtEnd ▸ adj_of_head mag intoFirst
    · have firstCircle := arrivesAtCircle first List.mem_cons_self
      have firstNear := towardCenter spouses arrivesAtCircle noHeads first List.mem_cons_self firstAtEnd
      have sourceCircle : source ≠ circleVertex := by
        intro eq
        exact (List.nodup_cons.mp whole).1 (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton.mpr eq)))
      exact propagate_adjacency_past_discriminating_parent mag sourceCenter intoFirst firstNear firstCircle
        sourceAdjCircle adjCircle circleAtCenterEdge (noHeads first List.mem_cons_self)
        (fun parent mark => earlierP1 source first sourceCircle parent intoFirst mark firstCircle)
  exact nonadjSourceCenter firstAdj

#print axioms propagate_adjacency_past_discriminating_parent
#print axioms discriminating_source_cannot_be_child_of_center
#print axioms head_propagates_from_reversed_discrimination

end CtfLean.P1DiscriminatingAdjacency
