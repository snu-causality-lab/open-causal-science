import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.LEGMarkMaximality

/-! The local mark change preserves the graphical tests in the
Spirtes–Richardson characterization of Markov equivalence. -/

namespace CtfLean.LEGMarkEquivalence

open BowDownward LatentProjection MSeparation MAGMarkExtension LEGMarkSelection
open LEGMarkSchedule LEGMarkMaximality

variable {V : Type} {g h : Diagram V} {a b : V}

def HeadInto (g : Diagram V) (x y : V) : Prop :=
  g.directed x y ∨ Spouses g x y

def TripleCollider (g : Diagram V) (x y z : V) : Prop :=
  HeadInto g x y ∧ HeadInto g z y

def UnshieldedCollider (g : Diagram V) (x y z : V) : Prop :=
  x ≠ z ∧ ¬ GraphAdj g x z ∧ TripleCollider g x y z

/-- The common order of vertices on a discriminating path, with the
predecessor of the discriminated vertex singled out. -/
structure Discriminates (g : Diagram V) (source before center endpoint : V)
    (earlier : List V) : Prop where
  simple : (source :: (earlier ++ [before, center, endpoint])).Nodup
  nonadjacent : ¬ GraphAdj g source endpoint
  route : ∃ i j, MixedWalk g (ParentCollider g endpoint)
    source i center j (earlier ++ [before])
  final : GraphAdj g center endpoint

/-- Sufficiency in Ali–Richardson–Spirtes (2009), Theorem 4.1.
This is an explicit input to the local equivalence adapter below. -/
def CommonDiscriminatingPathCriterion (V : Type) : Prop :=
  ∀ (g h : Diagram V), BaseMAG g → BaseMAG h →
    (∀ x y, GraphAdj g x y ↔ GraphAdj h x y) →
    (∀ x y z, UnshieldedCollider g x y z ↔ UnshieldedCollider h x y z) →
    (∀ source before center endpoint earlier,
      Discriminates g source before center endpoint earlier →
      Discriminates h source before center endpoint earlier →
      (TripleCollider g before center endpoint ↔ TripleCollider h before center endpoint)) →
    MarkovEquivalent g h

private theorem adj_symm {x y : V} (adj : GraphAdj g x y) : GraphAdj g y x := by
  rcases adj with fwd | rev | pairs
  · exact .inr (.inl fwd)
  · exact .inl rev
  · exact .inr (.inr (pairs.elim Or.inr Or.inl))

private theorem head_into_markChanged_iff (arrow : g.directed a b) (x y : V) :
    HeadInto (markChanged g a b) x y ↔ HeadInto g x y ∨ (x = b ∧ y = a) := by
  classical
  constructor
  · rintro (direct | (old | ⟨rfl, rfl⟩) | (old | ⟨same, equal⟩))
    · exact .inl (.inl direct.1)
    · exact .inl (.inr (.inl old))
    · exact .inl (.inl arrow)
    · exact .inl (.inr (.inr old))
    · exact .inr ⟨equal, same⟩
  · rintro ((direct | (old | old)) | ⟨same, equal⟩)
    · by_cases removed : x = a ∧ y = b
      · exact .inr (.inl (.inr removed))
      · exact .inl ⟨direct, removed⟩
    · exact .inr (.inl (.inl old))
    · exact .inr (.inr (.inl old))
    · exact .inr (.inr (.inr ⟨equal, same⟩))

theorem markChanged_same_unshielded_colliders (arrow : g.directed a b)
    (parents : ParentsAndSpouses g a b) (x v y : V) :
    UnshieldedCollider g x v y ↔ UnshieldedCollider (markChanged g a b) x v y := by
  have skeleton := (reverse_mark_change arrow).sameSkeleton x y
  have contradict (candidate : V) (head : HeadInto g candidate a) : GraphAdj g candidate b := by
    rcases head with directed | spouse
    · exact .inl (parents.parent candidate directed)
    · exact (parents.spouse candidate spouse).elim Or.inl (fun e => .inr (.inr e))
  have left := head_into_markChanged_iff arrow x v
  have right := head_into_markChanged_iff arrow y v
  constructor
  · rintro ⟨xy, absent, one, two⟩
    exact ⟨xy, fun e => absent (skeleton.mp e), left.mpr (.inl one), right.mpr (.inl two)⟩
  · rintro ⟨xy, absent', one', two'⟩
    have absent : ¬ GraphAdj g x y := fun e => absent' (skeleton.mpr e)
    rcases left.mp one' with one | ⟨xIsHead, vIsTail⟩
    · rcases right.mp two' with two | ⟨rfl, rfl⟩
      · exact ⟨xy, absent, one, two⟩
      · exact (absent (contradict x one)).elim
    · subst x
      subst v
      rcases (head_into_markChanged_iff arrow y a).mp two' with two | ⟨rfl, _⟩
      · exact (absent (adj_symm (contradict y two))).elim
      · exact (xy rfl).elim

private theorem walk_only_parents {z x y : V} {i j : Bool} {inside : List V}
    (walk : MixedWalk g (ParentCollider g z) x i y j inside) (v : V) (mem : v ∈ inside) :
    g.directed v z := by
  obtain ⟨_, _, _, _, _, _, parent, _⟩ := walk.split mem
  exact parent.2.2

private theorem directed_of_adjacent_ancestor (mag : BaseMAG g) {x y : V}
    (adj : GraphAdj g x y) (ancestral : Ancestor g.directed x y) : g.directed x y := by
  rcases adj with direct | reverse | spouse
  · exact direct
  · exact (mag.acyclic y x reverse ancestral).elim
  · exact ((mag.ancestral x y spouse).1 ancestral).elim

theorem markChanged_same_discriminated_colliders (mag : BaseMAG g)
    (arrow : g.directed a b) (noDisc : ¬ HasDiscriminatingPath g a b)
    {source before center endpoint : V} {earlier : List V}
    (path : Discriminates g source before center endpoint earlier) :
    TripleCollider g before center endpoint ↔
      TripleCollider (markChanged g a b) before center endpoint := by
  have headLeft := head_into_markChanged_iff arrow before center
  have headRight := head_into_markChanged_iff arrow endpoint center
  constructor
  · rintro ⟨one, two⟩
    exact ⟨headLeft.mpr (.inl one), headRight.mpr (.inl two)⟩
  · rintro ⟨newLeft, newRight⟩
    obtain ⟨i, j, walk⟩ := path.route
    have notEmpty : earlier ++ [before] ≠ [] := by simp
    have sourceAway : source ≠ endpoint := fun eq =>
      (List.nodup_cons.mp path.simple).1
        (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr eq))))
    have oldRight : HeadInto g endpoint center := by
      rcases headRight.mp newRight with old | ⟨rfl, rfl⟩
      · exact old
      · exact (noDisc ⟨source, i, j, earlier ++ [before], sourceAway,
          path.nonadjacent, notEmpty, walk⟩).elim
    refine ⟨?_, oldRight⟩
    rcases headLeft.mp newLeft with old | ⟨beforeIsHead, centerIsTail⟩
    · exact old
    · subst before
      subst center
      have headParent := walk_only_parents walk b
        (List.mem_append_right _ List.mem_cons_self)
      have forward := directed_of_adjacent_ancestor mag path.final
        (.tail (.tail (.refl a) arrow) headParent)
      have swapped : HeadInto g endpoint a → False := by
        rintro (reverse | spouse)
        · exact mag.acyclic a endpoint forward (.tail (.refl endpoint) reverse)
        · exact (mag.ancestral endpoint a spouse).2 (.tail (.refl a) forward)
      exact (swapped oldRight).elim

/-- The local mark-change implication follows once the general
common-discriminating-path characterization is provided. -/
theorem local_sufficiency_of_common_discriminating_paths
    (criterion : CommonDiscriminatingPathCriterion V) : LocalMarkSufficiency V := by
  intro g a b mag arrow noAlt parents noDisc
  have newMAG := markChanged_preserves_maximality mag arrow noAlt parents noDisc
  exact ⟨newMAG, criterion g (markChanged g a b) mag newMAG
    (fun x y => ((reverse_mark_change arrow).sameSkeleton x y).symm)
    (markChanged_same_unshielded_colliders arrow parents)
    (fun _ _ _ _ _ old _ => markChanged_same_discriminated_colliders mag arrow noDisc old)⟩

#print axioms markChanged_same_unshielded_colliders
#print axioms markChanged_same_discriminated_colliders
#print axioms local_sufficiency_of_common_discriminating_paths

end CtfLean.LEGMarkEquivalence
