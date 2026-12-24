import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.VerifiedLEGInducedCover

/-! DAG orientation preserving old arrows and introducing no unshielded
colliders, for the directed/bidirected part of Zhang–Spirtes' LEG construction. -/

namespace CtfLean.CircleComponentOrientation

open BowDownward LatentProjection MaximalProjectionCompletion FiniteExogenous
open LEGRanking LEGMarkEquivalence DiscriminatingSectionPositions

variable {V : Type}

private theorem adj_reflect {g : Diagram V} {x y : V} (present : GraphAdj g x y) :
    GraphAdj g y x := by
  rcases present with forward | reverse | spouse
  · exact .inr (.inl forward)
  · exact .inl reverse
  · exact .inr (.inr (spouse.elim Or.inr Or.inl))

private theorem old_adjacency_distinct {g : Diagram V} (acyclic : Acyclic g)
    (ancestral : ∀ x y, Spouses g x y → ¬ Ancestor g.directed x y ∧ ¬ Ancestor g.directed y x)
    {x y : V} (adj : GraphAdj g x y) : x ≠ y := by
  intro same
  subst y
  rcases adj with direct | reverse | spouse
  · exact acyclic direct (.refl _)
  · exact acyclic reverse (.refl _)
  · exact (ancestral _ _ spouse).1 (.refl _)

/-- Lexicographic orientation, with a vertex-list index breaking ties in
the topological rank. Each old directed arrow keeps its direction. -/
def precedes [DecidableEq V] (rank : V → Nat) (vertices : List V) (x y : V) : Prop :=
  rank x < rank y ∨ (rank x = rank y ∧ vertices.idxOf x < vertices.idxOf y)

private theorem precedes_irreflexive [DecidableEq V]
    (rank : V → Nat) (vertices : List V) (x : V) : ¬ precedes rank vertices x x := by
  intro impossible
  rcases impossible with prior | ⟨_, earlier⟩ <;> omega

private theorem precedes_transitive [DecidableEq V]
    (rank : V → Nat) (vertices : List V) {x y z : V}
    (a : precedes rank vertices x y) (b : precedes rank vertices y z) :
    precedes rank vertices x z := by
  rcases a with first | ⟨firstEq, firstTie⟩
  · rcases b with second | ⟨secondEq, _⟩
    · exact .inl (Nat.lt_trans first second)
    · exact .inl (secondEq ▸ first)
  · rcases b with second | ⟨secondEq, secondTie⟩
    · exact .inl (firstEq.symm ▸ second)
    · exact .inr ⟨firstEq.trans secondEq, Nat.lt_trans firstTie secondTie⟩

private theorem precedes_total [DecidableEq V] (rank : V → Nat) (vertices : List V)
    (covers : ∀ v, v ∈ vertices) {x y : V} (different : x ≠ y) :
    precedes rank vertices x y ∨ precedes rank vertices y x := by
  rcases Nat.lt_trichotomy (rank x) (rank y) with before | tie | after
  · exact .inl (.inl before)
  · rcases Nat.lt_trichotomy (vertices.idxOf x) (vertices.idxOf y) with earlier | same | later
    · exact .inl (.inr ⟨tie, earlier⟩)
    · exact (different (index_unique (covers x) (covers y) same)).elim
    · exact .inr (.inr ⟨tie.symm, later⟩)
  · exact .inr (.inl after)

def orientSkeleton [DecidableEq V] (g : Diagram V) (rank : V → Nat) (vertices : List V) : Diagram V :=
  ⟨fun x y => GraphAdj g x y ∧ precedes rank vertices x y, fun _ _ => False⟩

private theorem ranked_adjacency_ancestry [DecidableEq V] (g : Diagram V) (rank : V → Nat)
    (vertices : List V) {x y : V}
    (path : Ancestor (orientSkeleton g rank vertices).directed x y) :
    x = y ∨ precedes rank vertices x y := by
  induction path with
  | refl => exact .inl rfl
  | tail _ arrow ih =>
    rcases ih with rfl | preceding
    · exact .inr arrow.2
    · exact .inr (precedes_transitive rank vertices preceding arrow.2)

private theorem oriented_acyclic [DecidableEq V] (g : Diagram V) (rank : V → Nat) (vertices : List V) :
    Acyclic (orientSkeleton g rank vertices) := by
  intro x y arrow returns
  rcases ranked_adjacency_ancestry g rank vertices returns with same | earlier
  · exact precedes_irreflexive rank vertices x (same ▸ arrow.2)
  · exact precedes_irreflexive rank vertices x (precedes_transitive rank vertices arrow.2 earlier)

private theorem no_spouses_head {h : Diagram V} (pure : ∀ x y, ¬ h.bidirected x y)
    {x y : V} {i : Bool} (head : markedEdge h x i y true) : h.directed x y := by
  rcases head with ⟨_, _, direct⟩ | ⟨_, impossible, _⟩ | ⟨_, _, spouse⟩
  · exact direct
  · cases impossible
  · exact (spouse.elim (pure _ _) (pure _ _)).elim

theorem pure_acyclic_is_MAG {h : Diagram V} (pure : ∀ x y, ¬ h.bidirected x y) (acyclic : Acyclic h) :
    BaseMAG h := by
  refine ⟨fun _ _ arrow => acyclic arrow, fun _ _ pair => (pair.elim (pure _ _) (pure _ _)).elim, ?_⟩
  intro s t induced
  obtain ⟨i, j, inside, original⟩ := induced
  cases original with
  | single _ edge =>
    rcases edge with ⟨_, _, direct⟩ | ⟨_, _, backward⟩ | ⟨_, _, spouse⟩
    · exact .inl direct
    · exact .inr (.inl backward)
    · exact .inr (.inr spouse)
  | prepend _ _ _ first opens suffix =>
    have fromStart := no_spouses_head pure first
    have routeToEnd := opens.resolve_left (acyclic fromStart)
    cases suffix with
    | single _ edge =>
      rcases edge with ⟨impossible, _, _⟩ | ⟨_, _, backward⟩ | ⟨_, _, pair⟩
      · cases impossible
      · exact (acyclic backward routeToEnd).elim
      · exact (pair.elim (pure _ _) (pure _ _)).elim
    | prepend _ _ _ impossible _ _ =>
      rcases impossible with ⟨falseIsTrue, _, _⟩ | ⟨_, falseIsTrue, _⟩ | ⟨_, _, pair⟩
      · cases falseIsTrue
      · cases falseIsTrue
      · exact (pair.elim (pure _ _) (pure _ _)).elim

/-- The directed/bidirected specialization of Zhang–Spirtes' Fact 4.
Only orient the old bidirected edges, preserving all directed edges and
the skeleton. Since orientation only drops heads, it preserves absence
of unshielded colliders. -/
theorem circle_component_DAG_orientation (finite : Enumerated V) (g : Diagram V)
    (acyclic : Acyclic g)
    (ancestral : ∀ x y, Spouses g x y → ¬ Ancestor g.directed x y ∧ ¬ Ancestor g.directed y x) :
    ∃ h : Diagram V, BaseMAG h ∧ (∀ x y, ¬ h.bidirected x y) ∧
      (∀ x y, GraphAdj g x y ↔ GraphAdj h x y) ∧
      Subrel g.directed h.directed ∧
      (∀ x y z, UnshieldedCollider h x y z → UnshieldedCollider g x y z) := by
  classical
  obtain ⟨vertices, covers⟩ := finite
  obtain ⟨rank, increasing⟩ := finite_acyclic_has_ranking ⟨vertices, covers⟩ g acyclic
  let h := orientSkeleton g rank vertices
  have noBidir : ∀ x y, ¬ h.bidirected x y := fun _ _ => id
  have same (x y : V) : GraphAdj g x y ↔ GraphAdj h x y := by
    constructor
    · intro adjacent
      rcases precedes_total rank vertices covers (old_adjacency_distinct acyclic ancestral adjacent) with
        xy | yx
      · exact .inl ⟨adjacent, xy⟩
      · exact .inr (.inl ⟨adj_reflect adjacent, yx⟩)
    · rintro (forward | backward | spouse)
      · exact forward.1
      · exact adj_reflect backward.1
      · exact (spouse.elim (noBidir _ _) (noBidir _ _)).elim
  have arrows : Subrel g.directed h.directed := fun {_ _} old => ⟨.inl old, .inl (increasing old)⟩
  have oldHead {x y : V} (head : HeadInto h x y) : HeadInto g x y := by
    rcases head with new | spouse
    · rcases new.1 with direct | backward | oldSpouse
      · exact .inl direct
      · exact (precedes_irreflexive rank vertices x
          (precedes_transitive rank vertices new.2 (.inl (increasing backward)))).elim
      · exact .inr oldSpouse
    · exact (spouse.elim (noBidir _ _) (noBidir _ _)).elim
  refine ⟨h, pure_acyclic_is_MAG noBidir (oriented_acyclic g rank vertices), noBidir, same, arrows, ?_⟩
  intro x y z collider
  exact ⟨collider.1, fun adjacent => collider.2.1 ((same x z).mp adjacent),
    oldHead collider.2.2.1, oldHead collider.2.2.2⟩

/-- Fact 4 with the no-unshielded-collider premise of the primary source. -/
theorem collider_free_DAG_extension (finite : Enumerated V) (g : Diagram V)
    (acyclic : Acyclic g)
    (ancestral : ∀ x y, Spouses g x y → ¬ Ancestor g.directed x y ∧ ¬ Ancestor g.directed y x)
    (noCollider : ∀ x y z, ¬ UnshieldedCollider g x y z) :
    ∃ h : Diagram V, BaseMAG h ∧ (∀ x y, ¬ h.bidirected x y) ∧
      (∀ x y, GraphAdj g x y ↔ GraphAdj h x y) ∧
      Subrel g.directed h.directed ∧ (∀ x y z, ¬ UnshieldedCollider h x y z) := by
  obtain ⟨h, mag, pure, skeleton, arrows, noNew⟩ :=
    circle_component_DAG_orientation finite g acyclic ancestral
  exact ⟨h, mag, pure, skeleton, arrows, fun x y z collider => noCollider x y z (noNew x y z collider)⟩

#print axioms pure_acyclic_is_MAG
#print axioms circle_component_DAG_orientation
#print axioms collider_free_DAG_extension

end CtfLean.CircleComponentOrientation
