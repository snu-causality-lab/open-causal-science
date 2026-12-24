import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.FiniteProjectionCover
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.InducedMAG

/-! A projected adjacency can remember the source collider walk that
induces it. Two such links can be joined at an interior projected tail. -/

namespace CtfLean.ContainedMAGColliderSegments

open BowDownward LatentProjection MaximalProjectionCompletion
open FiniteProjectionCover MAGMarkExtension InducedMAG

variable {V : Type} {source mag : Diagram V}

def InducingSegment (source : Diagram V) (retained : V → Prop)
    (left : V) (leftMark : Bool) (right : V) (rightMark : Bool) : Prop :=
  ∃ internal, ColliderWalk source (fun x => retained x ∧ EndpointAncestor source left right x)
    left leftMark right rightMark internal

theorem singleton_segment {retained : V → Prop} {x y : V} {a b : Bool}
    (mark : markedEdge source x a y b) : InducingSegment source retained x a y b :=
  ⟨[], .single mark⟩

private theorem collider_walk_mono {ok other : V → Prop}
    {x y : V} {a b : Bool} {internal : List V}
    (path : ColliderWalk source ok x a y b internal) (lift : ∀ z, ok z → other z) :
    ColliderWalk source other x a y b internal := by
  induction path with
  | single mark => exact .single mark
  | prepend mark allowed _ trailing => exact .prepend mark (lift _ allowed) trailing

theorem directed_of_tail_left {g : Diagram V} {x y : V} {b : Bool}
    (mark : markedEdge g x false y b) : g.directed x y := by
  rcases mark with ⟨_, _, direct⟩ | ⟨impossible, _⟩ | ⟨impossible, _⟩
  · exact direct
  · cases impossible
  · cases impossible

theorem directed_of_tail_right {g : Diagram V} {x y : V} {a : Bool}
    (mark : markedEdge g x a y false) : g.directed y x := by
  rcases mark with ⟨_, impossible, _⟩ | ⟨_, _, direct⟩ | ⟨_, impossible, _⟩
  · cases impossible
  · exact direct
  · cases impossible

theorem directed_ancestry_of_raw_tail (acyclic : Acyclic source) {retained : V → Prop} {x y : V} {b : Bool}
    (segment : InducingSegment source retained x false y b) : Ancestor source.directed x y := by
  obtain ⟨_, path⟩ := segment
  cases path with
  | single direct => exact .tail (.refl _) (directed_of_tail_left direct)
  | prepend step via _ =>
    exact via.2.elim (fun returns => (acyclic (directed_of_tail_left step) returns).elim)
      (ancestor_trans (.tail (.refl _) (directed_of_tail_left step)))

theorem projection_of_source_segment {retained : V → Prop} {x y : V} {a b : Bool}
    (acyclic : Acyclic source) (projected : ProjectsTo source mag) (apart : x ≠ y)
    (segment : InducingSegment source retained x a y b) :
    ∃ leftMark rightMark, markedEdge mag x leftMark y rightMark ∧ (a = false → leftMark = false) := by
  classical
  have ancestryOfTail (rawTail : a = false) : Ancestor source.directed x y :=
    directed_ancestry_of_raw_tail acyclic (rawTail ▸ segment)
  obtain ⟨_, path⟩ := segment
  have flattened := collider_walk_mono path (fun _ h => h.2)
  obtain ⟨l, r, internal, short, _, _⟩ := simplify_collider_walk flattened apart
  have adjacent : projectedAdj source x y := ⟨l, r, internal, short⟩
  by_cases forward : Ancestor source.directed x y
  · exact ⟨false, true, .inl ⟨rfl, rfl, (projected.directed x y).mp ⟨adjacent, forward⟩⟩, fun _ => rfl⟩
  · have backwardShape (rawTail : a = false) : False := forward
      (ancestryOfTail rawTail)
    by_cases backward : Ancestor source.directed y x
    · have reverseEdge := (projected.directed y x).mp ⟨projected_adjacency_symmetric adjacent, backward⟩
      exact ⟨true, false, .inr (.inl ⟨rfl, rfl, reverseEdge⟩), fun off => (backwardShape off).elim⟩
    · have spouse := (projected.bidirected x y).mp ⟨adjacent, forward, backward⟩
      exact ⟨true, true, .inr (.inr ⟨rfl, rfl, spouse⟩), fun off => (backwardShape off).elim⟩

theorem combine_source_inducing_segments {retained : V → Prop} {x mid y : V} {a b : Bool}
    (first : InducingSegment source retained x a mid true)
    (second : InducingSegment source retained mid true y b)
    (internal : retained mid)
    (toward : Ancestor source.directed mid x ∨ Ancestor source.directed mid y) :
    InducingSegment source retained x a y b := by
  obtain ⟨L, left⟩ := first
  obtain ⟨R, right⟩ := second
  have left' := collider_walk_mono left (other := fun v => retained v ∧ EndpointAncestor source x y v)
    (fun _ h => ⟨h.1, h.2.elim Or.inl (fun path =>
      toward.elim (fun tx => .inl (ancestor_trans path tx)) (fun ty => .inr (ancestor_trans path ty)))⟩)
  have right' := collider_walk_mono right (other := fun v => retained v ∧ EndpointAncestor source x y v)
    (fun _ h => ⟨h.1, h.2.elim (fun path =>
      toward.elim (fun tx => .inl (ancestor_trans path tx)) (fun ty => .inr (ancestor_trans path ty))) Or.inr⟩)
  exact ⟨L ++ mid :: R, left'.join rfl ⟨internal, toward⟩ right'⟩

theorem combine_segments_at_projected_tail {retained : V → Prop} {x mid y : V}
    {a b a' b' c d : Bool} (included : Includes mag source)
    (first : InducingSegment source retained x a mid true)
    (second : InducingSegment source retained mid true y b)
    (internal : retained mid) (left : markedEdge mag x a' mid c) (right : markedEdge mag mid d y b')
    (fails : c = false ∨ d = false) : InducingSegment source retained x a y b := by
  apply combine_source_inducing_segments first second internal
  rcases fails with off | off
  · exact .inl (.tail (.refl _) (included.1 (directed_of_tail_right (off ▸ left))))
  · exact .inr (.tail (.refl _) (included.1 (directed_of_tail_left (off ▸ right))))

#print axioms projection_of_source_segment
#print axioms combine_segments_at_projected_tail

end CtfLean.ContainedMAGColliderSegments
