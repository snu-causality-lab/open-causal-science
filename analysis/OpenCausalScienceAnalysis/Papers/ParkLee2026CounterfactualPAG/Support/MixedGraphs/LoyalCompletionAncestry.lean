import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.LoyalCompletionTriangles

/-! Shortest directed and almost directed cycles in a loyal completion.
Beyond triangles, a changed arrow would force a shorter cycle through
the chord of an old unshielded collider. -/

namespace CtfLean.LoyalCompletionAncestry

open BowDownward LatentProjection MaximalProjectionCompletion
open LEGMarkEquivalence LoyalMAGCompletion InvariantMarkBalance InvariantUnshieldedColliders
open LoyalCompletionTriangles ShortestDirectedRoutes

variable {V : Type} {base circle : Diagram V}

private theorem flipped_spouses {g : Diagram V} {x y : V} (paired : Spouses g x y) : Spouses g y x :=
  paired.elim Or.inr Or.inl

private theorem flipped_adj {g : Diagram V} {x y : V} (edge : GraphAdj g x y) : GraphAdj g y x := by
  rcases edge with forward | reverse | spouse
  · exact .inr (.inl forward)
  · exact .inl reverse
  · exact .inr (.inr (flipped_spouses spouse))

private theorem complete_opposite_arrows_impossible (acyclic : Acyclic circle) {x y : V}
    (arrow : (completeWith base circle).directed x y)
    (reverse : (completeWith base circle).directed y x) : False := by
  rcases arrow.2 with fixed | changed
  · exact (completed_tail_is_not_invariant_head reverse) fixed.1
  rcases reverse.2 with fixed | changedBack
  · exact (completed_tail_is_not_invariant_head arrow) fixed.1
  exact acyclic changed.2 (.tail (.refl y) changedBack.2)

private theorem complete_arrow_spouse_impossible {x y : V}
    (arrow : (completeWith base circle).directed x y)
    (pair : Spouses (completeWith base circle) x y) : False :=
  completed_tail_is_not_invariant_head arrow (pair.elim (fun p => p.2.2) (fun p => p.2.1))

private theorem route_concat {r : Rel V} {s x t : V} {a b : List V}
    (early : DirectedRoute r s a x) (late : DirectedRoute r x b t) :
    DirectedRoute r s (a ++ b) t := by
  induction early with
  | here => exact late
  | step e _ ih => exact .step e (ih late)

private theorem route_snoc {r : Rel V} {s x y : V} {front : List V}
    (before : DirectedRoute r s front x) (last : r x y) :
    DirectedRoute r s (front ++ [y]) y := route_concat before (.step last (.here y))

def Closes (g : Diagram V) (s t : V) : Prop :=
  g.directed t s ∨ Spouses g s t

def BadRouteLength (g : Diagram V) (n : Nat) : Prop :=
  ∃ s t after, DirectedRoute g.directed s after t ∧ Closes g s t ∧ after.length = n

private theorem chord_shortens {g : Diagram V} {n : Nat}
    (least : ∀ m, BadRouteLength g m → n ≤ m)
    {s t x y : V} {before middle after : List V}
    (earlier : DirectedRoute g.directed s before x)
    (between : DirectedRoute g.directed x middle y)
    (later : DirectedRoute g.directed y after t) (closing : Closes g s t)
    (counts : before.length + middle.length + after.length = n)
    (strict : 1 < middle.length) (inside : middle.length < n) :
    ¬ GraphAdj g x y := by
  rintro (shortcut | back | spouses)
  · have shortened : DirectedRoute g.directed s (before ++ y :: after) t :=
      route_concat earlier (.step shortcut later)
    have tooShort := least _ ⟨s, t, _, shortened, closing, rfl⟩
    simp only [List.length_append, List.length_cons] at tooShort
    omega
  · exact Nat.not_lt_of_ge (least _ ⟨x, y, _, between, .inl back, rfl⟩) inside
  · exact Nat.not_lt_of_ge (least _ ⟨x, y, _, between, .inr spouses, rfl⟩) inside

private inductive Previous (g : Diagram V) (s t : V) : V → List V → Prop
  | atStart : Previous g s t s []
  | inside : DirectedRoute g.directed s front prev → g.directed prev x →
      Previous g s t x (front ++ [x])

private theorem opened_edge_was_original (mag : BaseMAG base)
    (orientAcyclic : Acyclic circle)
    (keeps : Subrel (circleSubdiagram base).directed circle.directed)
    (sameSkeleton : ∀ x y, GraphAdj base x y ↔ GraphAdj (completeWith base circle) x y)
    {x y prev : V} (previousHead : HeadInto (completeWith base circle) prev x)
    (next : (completeWith base circle).directed x y)
    (separate : prev ≠ y) (noChord : ¬ GraphAdj (completeWith base circle) prev y) :
    base.directed x y := by
  have old := loyal_circle_completion_drops_heads mag (fun _ _ e => orientAcyclic e)
    keeps (.inl next)
  rcases old with directs | spouse
  · exact directs
  · have before := loyal_circle_completion_drops_heads mag (fun _ _ e => orientAcyclic e) keeps previousHead
    have triple : UnshieldedCollider base prev x y :=
      ⟨separate, fun e => noChord ((sameSkeleton prev y).mp e),
        before, .inr (flipped_spouses spouse)⟩
    have fixedAtTail := (unshielded_collider_heads_invariant mag triple).2
    exact (completed_tail_is_not_invariant_head next fixedAtTail).elim

private theorem chordless_bad_route_uses_old_arrows (mag : BaseMAG base)
    (orientAcyclic : Acyclic circle) (keeps : Subrel (circleSubdiagram base).directed circle.directed)
    (sameSkeleton : ∀ x y, GraphAdj base x y ↔ GraphAdj (completeWith base circle) x y)
    {s t x : V} {n : Nat} {passed after : List V}
    (minimum : ∀ m, BadRouteLength (completeWith base circle) m → n ≤ m)
    (long : 2 < n)
    (closing : Closes (completeWith base circle) s t)
    (previous : Previous (completeWith base circle) s t x passed)
    (later : DirectedRoute (completeWith base circle).directed x after t)
    (counts : passed.length + after.length = n) :
    DirectedRoute base.directed x after t := by
  induction later generalizing passed with
  | here _ => exact .here _
  | @step x y rest t next remaining ih =>
    have oldNext : base.directed x y := by
      cases previous with
      | atStart =>
        have previousHead : HeadInto (completeWith base circle) t s := by
          rcases closing with arrow | paired
          · exact .inl arrow
          · exact .inr (flipped_spouses paired)
        have unequal : t ≠ y := by
          intro same
          subst t
          rcases closing with arrow | paired
          · exact complete_opposite_arrows_impossible orientAcyclic next arrow
          · exact complete_arrow_spouse_impossible next paired
        have lengthSplit : ([y] : List V).length + rest.length + ([] : List V).length = n := by
          simp only [List.length_cons, List.length_nil, Nat.zero_add] at counts
          simp only [List.length_cons, List.length_nil, Nat.add_zero]
          omega
        have restLong : 1 < rest.length := by
          simp only [List.length_cons, List.length_nil, Nat.zero_add] at counts
          omega
        have restShort : rest.length < n := by
          simp only [List.length_cons, List.length_nil, Nat.zero_add] at counts
          omega
        have noAdj := chord_shortens minimum (.step next (.here y)) remaining (.here t)
          closing lengthSplit restLong restShort
        exact opened_edge_was_original mag orientAcyclic keeps sameSkeleton previousHead next unequal
          (fun e => noAdj (flipped_adj e))
      | inside before anchor =>
        rename_i front prev
        have separate : _ ≠ y := fun eq => complete_opposite_arrows_impossible orientAcyclic next (eq ▸ anchor)
        have introduced : DirectedRoute (completeWith base circle).directed _ [x, y] y :=
          .step anchor (.step next (.here y))
        have lengthSplit : front.length + ([x, y] : List V).length + rest.length = n := by
          simp only [List.length_append, List.length_cons, List.length_nil] at counts ⊢
          omega
        have noAdj := chord_shortens minimum before introduced remaining closing lengthSplit (by simp) long
        exact opened_edge_was_original mag orientAcyclic keeps sameSkeleton (.inl anchor) next separate noAdj
    have withNext : Previous (completeWith base circle) s t y (passed ++ [y]) := by
      cases previous with
      | atStart => exact .inside (.here s) next
      | inside before anchor => exact .inside (route_snoc before anchor) next
    refine .step oldNext (ih closing withNext ?_)
    simp only [List.length_append, List.length_cons, List.length_nil] at counts ⊢
    omega

private theorem no_bad_completion_routes (mag : BaseMAG base)
    (balance : InvariantHeadBalance base)
    (orientAcyclic : Acyclic circle)
    (keeps : Subrel (circleSubdiagram base).directed circle.directed)
    (sameSkeleton : ∀ x y, GraphAdj base x y ↔ GraphAdj (completeWith base circle) x y) :
    ¬ ∃ n, BadRouteLength (completeWith base circle) n := by
  intro bad
  obtain ⟨n, ⟨s, t, rest, route, closure, size⟩, smallest⟩ := nat_minimum bad
  by_cases long : 2 < n
  · have old := chordless_bad_route_uses_old_arrows mag orientAcyclic keeps sameSkeleton
      smallest long closure (.atStart) route (by simpa only [List.length_nil, Nat.zero_add] using size)
    rcases closure with closes | spouses
    · have original := loyal_circle_completion_drops_heads mag (fun _ _ e => orientAcyclic e)
        keeps (.inl closes)
      rcases original with direct | pair
      · exact mag.acyclic t s direct old.ancestor
      · exact (mag.ancestral t s pair).2 old.ancestor
    · have original := complete_spouses_are_invariant spouses base mag (fun _ _ _ _ _ _ => Iff.rfl)
      exact (mag.ancestral s t original).1 old.ancestor
  · cases route with
    | here =>
      rcases closure with loop | spouse
      · have original := loyal_circle_completion_drops_heads mag (fun _ _ e => orientAcyclic e)
          keeps (.inl loop)
        rcases original with directed | originalSpouse
        · exact mag.acyclic _ _ directed (.refl _)
        · exact (mag.ancestral _ _ originalSpouse).1 (.refl _)
      · have original := complete_spouses_are_invariant spouse base mag (fun _ _ _ _ _ _ => Iff.rfl)
        exact (mag.ancestral _ _ original).1 (.refl _)
    | step first tail =>
      cases tail with
      | here =>
        exact closure.elim (complete_opposite_arrows_impossible orientAcyclic first)
          (complete_arrow_spouse_impossible first)
      | step second last =>
        cases last with
        | here =>
          exact closure.elim (loyal_completion_no_directed_triangle mag balance orientAcyclic first second)
            (loyal_completion_no_almost_directed_triangle mag balance first second)
        | step _ _ =>
          simp only [List.length_cons] at size
          omega

theorem loyal_completion_is_acyclic_and_ancestral (mag : BaseMAG base)
    (balance : InvariantHeadBalance base) (orientAcyclic : Acyclic circle)
    (pure : ∀ x y, ¬ circle.bidirected x y)
    (sameCircles : ∀ x y, GraphAdj (circleSubdiagram base) x y ↔ GraphAdj circle x y)
    (keeps : Subrel (circleSubdiagram base).directed circle.directed) :
    Acyclic (completeWith base circle) ∧
      ∀ x y, Spouses (completeWith base circle) x y →
        ¬ Ancestor (completeWith base circle).directed x y ∧
        ¬ Ancestor (completeWith base circle).directed y x := by
  have noBad := no_bad_completion_routes mag balance orientAcyclic keeps
    (completed_marks_keep_skeleton pure sameCircles)
  constructor
  · intro x y directed returnRoute
    obtain ⟨through, path⟩ := Ancestor.has_directed_route returnRoute
    exact noBad ⟨through.length, y, x, through, path, .inl directed, rfl⟩
  · intro x y pair
    constructor
    · intro forward
      obtain ⟨through, path⟩ := Ancestor.has_directed_route forward
      exact noBad ⟨through.length, x, y, through, path, .inr pair, rfl⟩
    · intro backward
      obtain ⟨through, path⟩ := Ancestor.has_directed_route backward
      exact noBad ⟨through.length, y, x, through, path, .inr (flipped_spouses pair), rfl⟩

#print axioms loyal_completion_is_acyclic_and_ancestral

end CtfLean.LoyalCompletionAncestry
