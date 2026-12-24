import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ReciprocalDiscriminatingPaths

/-! Positional cuts of marked active paths and promotion of a finite
discriminating prefix to a bound on the order of its final triple. -/

namespace CtfLean.MinimalPathTriples

open BowDownward LatentProjection MSeparation MActiveWalks
open LEGMarkSelection LEGMarkEquivalence DiscriminatingPathTransfer OrderedMAGTriples
open MinimalActiveSplices MinimalDiscrimination

variable {V : Type} {g : Diagram V} {condition : V → Prop}

private theorem flip_step {x y : V} {i j : Bool} (edge : markedEdge g x i y j) :
    markedEdge g y j x i := by
  rcases edge with ⟨rfl, rfl, forward⟩ | ⟨rfl, rfl, backward⟩ | ⟨rfl, rfl, spouses⟩
  · exact .inr (.inl ⟨rfl, rfl, forward⟩)
  · exact .inl ⟨rfl, rfl, backward⟩
  · exact .inr (.inr ⟨rfl, rfl, spouses.elim Or.inr Or.inl⟩)

private theorem adj_of_incident {x y : V} {i j : Bool}
    (e : markedEdge g x i y j) : GraphAdj g x y := by
  rcases e with ⟨_, _, forward⟩ | ⟨_, _, backward⟩ | ⟨_, _, spouses⟩
  · exact .inl forward
  · exact .inr (.inl backward)
  · exact .inr (.inr spouses)

private theorem backward_prefix_cut {center s : V} {i last : Bool} {backwards : List V}
    (path : MixedWalk g (ActiveAt g condition) center i s last backwards) :
    ∃ near mark earlier, Before g condition s near backwards.reverse mark ∧
      markedEdge g near mark center i ∧ s :: backwards.reverse = earlier ++ [near] := by
  cases path with
  | edge one => exact ⟨s, last, [], .atEndpoint s last, flip_step one, rfl⟩
  | prepend edge turn rest =>
    rename_i _ _ _ interior
    have reflected : ActiveAt g condition _ _ _ :=
      ⟨fun both => turn.1 ⟨both.2, both.1⟩, fun absent => turn.2 (fun both => absent ⟨both.2, both.1⟩)⟩
    exact ⟨_, _, s :: interior.reverse, by
        simpa only [List.reverse_cons] using Before.atInterior rest.reverse_active reflected,
      flip_step edge, by simp only [List.reverse_cons, List.cons_append]⟩

/-- A positional center of any active path has exactly the two cuts
needed by the minimal-path shortcut lemma. The sequence equations expose
its three consecutive vertices even beside either endpoint. -/
theorem active_path_triple_cuts {s t center : V} {i j : Bool} {before after : List V}
    (path : MixedWalk g (ActiveAt g condition) s i t j (before ++ center :: after)) :
    ∃ x y leave arrive preceding following,
      Before g condition s x before leave ∧
      MixedWalk g (ActiveAt g condition) x leave y arrive [center] ∧
      Before g condition t y after.reverse arrive ∧
      s :: before = preceding ++ [x] ∧ after ++ [t] = y :: following := by
  obtain ⟨head, tail, left, active, right⟩ := MixedWalk.splitAt before after path
  obtain ⟨x, leave, preceding, first, enter, firstShape⟩ := backward_prefix_cut left.reverse_active
  obtain ⟨y, arrive, afterRev, final, depart, finalShape⟩ := backward_prefix_cut right
  have reflective : after ++ [t] = y :: afterRev.reverse := by
    have shape := congrArg List.reverse finalShape
    simpa only [List.reverse_cons, List.reverse_reverse, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.reverse_nil,
      List.nil_append] using shape
  exact ⟨x, y, leave, arrive, preceding, afterRev.reverse, by
    simpa only [List.reverse_reverse] using first, .prepend enter active (.edge (flip_step depart)),
    final, by simpa only [List.reverse_reverse] using firstShape, reflective⟩

theorem ordered_at_most_of_le {a b c : V} {n k : Nat}
    (order : OrderedAtMost g n a b c) (above : n ≤ k) :
    OrderedAtMost g k a b c := by
  induction above with
  | refl => exact order
  | step _ ih => exact .inl ih

theorem uniform_order_bound {s t : V} {inside : List V}
    (ordered : Triples (fun x y z => ∃ n, OrderedAtMost g n x y z) s inside t) :
    ∃ n, Triples (OrderedAtMost g n) s inside t := by
  induction inside generalizing s with
  | nil => exact ⟨0, trivial⟩
  | cons v rest ih =>
    obtain ⟨near, first⟩ := ordered.1
    obtain ⟨far, others⟩ := ih ordered.2
    refine ⟨max near far, ordered_at_most_of_le first (Nat.le_max_left _ _), ?_⟩
    exact Triples.imp (fun _ _ _ proof => ordered_at_most_of_le proof (Nat.le_max_right _ _)) others

private theorem head_of_arrival {x y : V} {i : Bool} (edge : markedEdge g x i y true) :
    HeadInto g x y := by
  rcases edge with ⟨_, _, forward⟩ | ⟨_, impossible, _⟩ | ⟨_, _, spouses⟩
  · exact .inl forward
  · cases impossible
  · exact .inr spouses

private theorem route_starts_with_head {source t : V} {j : Bool} {inside : List V}
    {check : V → Bool → Bool → Prop} (path : MixedWalk g check source true t j inside) :
    HeadInto g (inside.headD t) source := by
  cases path with
  | edge step => exact head_of_arrival (flip_step step)
  | prepend step _ _ => exact head_of_arrival (flip_step step)

theorem all_parent_triples_are_colliders {source t endpoint : V} {i j : Bool} {inside : List V}
    (path : MixedWalk g (ParentCollider g endpoint) source i t j inside) :
    Triples (TripleCollider g) source inside t := by
  induction path with
  | edge => trivial
  | prepend step included suffix ih =>
    obtain ⟨rfl, rfl, _⟩ := included
    exact ⟨⟨head_of_arrival step, route_starts_with_head suffix⟩, ih⟩

private theorem merge_triple_properties {s t : V} {inside : List V} {p q : V → V → V → Prop}
    (allP : Triples p s inside t) (allQ : Triples q s inside t) :
    Triples (fun x y z => p x y z ∧ q x y z) s inside t := by
  induction inside generalizing s with
  | nil => trivial
  | cons _ _ ih => exact ⟨⟨allP.1, allQ.1⟩, ih allP.2 allQ.2⟩

theorem order_from_ordered_discriminating_prefix {source before center endpoint : V} {earlier : List V}
    (path : Discriminates g source before center endpoint earlier)
    (prior : Triples (fun x y z => ∃ n, OrderedAtMost g n x y z) source (earlier ++ [before]) center) :
    ∃ n, OrderedAtMost g n before center endpoint := by
  obtain ⟨high, bounded⟩ := uniform_order_bound prior
  obtain ⟨_, _, route⟩ := path.route
  have heads := all_parent_triples_are_colliders route
  exact ⟨high + 1, .inr ⟨source, before, endpoint, earlier, .inl ⟨rfl, rfl⟩, path,
    merge_triple_properties bounded heads⟩⟩

theorem any_minimal_active_center_unshielded_or_discriminated
    {s t center : V} {inside : List V} (mag : BaseMAG g)
    (minimal : MinimalActive g condition s t inside) (atCenter : center ∈ inside) :
    ∃ x y frontage remainder,
      s :: (inside ++ [t]) = frontage ++ [x, center, y] ++ remainder ∧
      GraphAdj g x center ∧ GraphAdj g center y ∧
      ((¬ GraphAdj g x y) ∨
      (∃ source prior, Discriminates g source x center y prior ∧
        SectionOf (s :: (inside ++ [t])) (source :: (prior ++ [x, center, y]))) ∨
      (∃ source prior, Discriminates g source y center x prior ∧
        SectionOf (s :: (inside ++ [t])).reverse (source :: (prior ++ [y, center, x])))) := by
  classical
  obtain ⟨before, after, rfl⟩ := List.append_of_mem atCenter
  obtain ⟨i, j, actual⟩ := minimal.active
  obtain ⟨x, y, leave, arrive, frontage, remainder, left, middle, right, leftShape, rightShape⟩ :=
    active_path_triple_cuts actual
  have consecutive : s :: ((before ++ center :: after) ++ [t]) =
      frontage ++ [x, center, y] ++ remainder := by
    have append := congrArg (fun xs => xs ++ center :: (after ++ [t])) leftShape
    simpa only [List.cons_append, List.append_assoc, List.singleton_append,
      List.nil_append, rightShape] using append
  have xCenter : GraphAdj g x center := by
    cases middle with
    | prepend initial _ _ => exact adj_of_incident initial
  have centerY : GraphAdj g center y := by
    cases middle with
    | prepend _ _ final =>
      cases final with
      | edge step => exact adj_of_incident step
  refine ⟨x, y, frontage, remainder, consecutive, xCenter, centerY, ?_⟩
  by_cases shielded : GraphAdj g x y
  · have same : MinimalActive g condition s t (before ++ [center] ++ after) := by
      simpa only [List.append_assoc, List.singleton_append] using minimal
    have either := minimal_shielded_triple_has_discriminating_section mag same left middle right shielded
    right
    simpa only [List.append_assoc, List.singleton_append] using either
  · exact .inl shielded

#print axioms active_path_triple_cuts
#print axioms order_from_ordered_discriminating_prefix
#print axioms any_minimal_active_center_unshielded_or_discriminated

end CtfLean.MinimalPathTriples
