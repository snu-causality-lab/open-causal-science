import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.LoyalMAGCompletion

/-! Unshielded collider marks are invariant in the Markov equivalence class. -/

namespace CtfLean.InvariantUnshieldedColliders

open BowDownward LatentProjection MSeparation MActiveWalks
open LEGMarkSelection LEGMarkEquivalence ScoredActiveSplices LoyalMAGCompletion

variable {V : Type} {g h : Diagram V}

private theorem can_mark_pair {graph : Diagram V} {x y : V} (has : GraphAdj graph x y) :
    ∃ i j, markedEdge graph x i y j := by
  rcases has with direct | backwards | spouse
  · exact ⟨false, true, .inl ⟨rfl, rfl, direct⟩⟩
  · exact ⟨true, false, .inr (.inl ⟨rfl, rfl, backwards⟩)⟩
  · exact ⟨true, true, .inr (.inr ⟨rfl, rfl, spouse⟩)⟩

private theorem mark_incoming_head {graph : Diagram V} {x y : V} {i j : Bool}
    (graphMAG : BaseMAG graph) (edge : markedEdge graph x i y j) :
    j = true ↔ HeadInto graph x y := by
  rcases edge with ⟨rfl, rfl, forward⟩ | ⟨rfl, rfl, reverse⟩ | ⟨rfl, rfl, pair⟩
  · exact ⟨fun _ => .inl forward, fun _ => rfl⟩
  · exact ⟨fun impossible => Bool.noConfusion impossible, fun conflict => False.elim (by
      rcases conflict with forward | spouse
      · exact graphMAG.acyclic y x reverse (.tail (.refl x) forward)
      · exact (graphMAG.ancestral x y spouse).2 (.tail (.refl y) reverse))⟩
  · exact ⟨fun _ => .inr pair, fun _ => rfl⟩

private theorem head_means_adj {graph : Diagram V} {x y : V} (head : HeadInto graph x y) : GraphAdj graph x y :=
  head.elim Or.inl (fun spouse => .inr (.inr spouse))

theorem equivalent_MAG_preserves_unshielded (old : BaseMAG g) (new : BaseMAG h)
    (sameClass : MarkovEquivalent g h) {x b y : V} (collider : UnshieldedCollider g x b y) :
    UnshieldedCollider h x b y := by
  classical
  have skeleton := equivalent_same_skeleton old new sameClass
  let sep := AncestorSeparator g x y
  have blocked : MSeparated g sep x y := baseMAG_ancestor_separator old collider.2.1
  have newBlocked : MSeparated h sep x y := fun joins =>
    blocked ((sameClass x y sep collider.1 (fun s => s.2.1 rfl) (fun t => t.2.2 rfl)).mpr joins)
  obtain ⟨xMark, enterOld, firstOld⟩ := can_mark_pair (head_means_adj collider.2.2.1)
  obtain ⟨yMark, leaveOld, secondOldRev⟩ := can_mark_pair (head_means_adj collider.2.2.2)
  have enter : enterOld = true := (mark_incoming_head old firstOld).mpr collider.2.2.1
  have leave : leaveOld = true := (mark_incoming_head old secondOldRev).mpr collider.2.2.2
  subst enterOld
  subst leaveOld
  have bExcluded : ¬ sep b := by
    intro included
    have allowed : ActiveAt g sep b true true :=
      ⟨fun _ => ⟨b, included, .refl b⟩, fun wrong => (wrong ⟨rfl, rfl⟩).elim⟩
    exact blocked ((active_walk_iff_mconnected g sep x y collider.1).mp
      ⟨xMark, yMark, [b], .prepend firstOld allowed (.edge (flip_marked_edge secondOldRev))⟩)
  obtain ⟨xMarkNew, enterNew, firstNew⟩ :=
    can_mark_pair ((skeleton x b).mp (head_means_adj collider.2.2.1))
  obtain ⟨yMarkNew, leaveNew, secondNewRev⟩ :=
    can_mark_pair ((skeleton y b).mp (head_means_adj collider.2.2.2))
  have both : enterNew = true ∧ leaveNew = true := by
    apply Classical.byContradiction
    intro absent
    have allowed : ActiveAt h sep b enterNew leaveNew :=
      ⟨fun added => (absent added).elim, fun _ => bExcluded⟩
    exact newBlocked ((active_walk_iff_mconnected h sep x y collider.1).mp
      ⟨xMarkNew, yMarkNew, [b], .prepend firstNew allowed (.edge (flip_marked_edge secondNewRev))⟩)
  exact ⟨collider.1, fun e => collider.2.1 ((skeleton _ _).mpr e),
    (mark_incoming_head new firstNew).mp both.1, (mark_incoming_head new secondNewRev).mp both.2⟩

theorem unshielded_collider_heads_invariant (mag : BaseMAG g) {x b y : V}
    (collider : UnshieldedCollider g x b y) :
    InvariantHead g x b ∧ InvariantHead g y b :=
  ⟨fun _ other same => (equivalent_MAG_preserves_unshielded mag other same collider).2.2.1,
    fun _ other same => (equivalent_MAG_preserves_unshielded mag other same collider).2.2.2⟩

private theorem circle_head {x y : V} (head : HeadInto (circleSubdiagram g) x y) :
    HeadInto g x y ∧ CirclePair g x y := by
  rcases head with direct | spouses
  · exact ⟨.inl direct.1, direct.2⟩
  · rcases spouses with forward | reverse
    · exact ⟨.inr (.inl forward.1), forward.2⟩
    · exact ⟨.inr (.inr reverse.1), ⟨reverse.2.2, reverse.2.1⟩⟩

theorem circle_unshielded_collider_requires_non_circle_chord (mag : BaseMAG g) {x b y : V}
    (collider : UnshieldedCollider (circleSubdiagram g) x b y) :
    GraphAdj g x y := by
  apply Classical.byContradiction
  intro absent
  have old := circle_head collider.2.2.1
  have other := circle_head collider.2.2.2
  exact old.2.1 (unshielded_collider_heads_invariant mag ⟨collider.1, absent, old.1, other.1⟩).1

/-- The circle component cannot create an unshielded collider if all
chords of its collider triples in the original graph remain in it. -/
theorem circle_collider_free_of_retained_chords (mag : BaseMAG g)
    (retains : ∀ x b y, TripleCollider (circleSubdiagram g) x b y → GraphAdj g x y →
      GraphAdj (circleSubdiagram g) x y) :
    ∀ x b y, ¬ UnshieldedCollider (circleSubdiagram g) x b y := by
  intro x b y collider
  exact collider.2.1 (retains x b y collider.2.2
    (circle_unshielded_collider_requires_non_circle_chord mag collider))

#print axioms equivalent_MAG_preserves_unshielded
#print axioms circle_unshielded_collider_requires_non_circle_chord

end CtfLean.InvariantUnshieldedColliders
