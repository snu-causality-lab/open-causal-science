import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.OrderedActivePathTransfer

/-! Extending a run of conditioned parents on one side of a shielded
triple to find a discriminating piece. -/

namespace CtfLean.MinimalDiscrimination

open BowDownward LatentProjection MSeparation MActiveWalks MaximalProjectionCompletion
open LEGMarkSelection LEGMarkEquivalence MinimalActiveSplices

variable {V : Type} {g : Diagram V} {condition : V → Prop}

def SectionOf (whole piece : List V) : Prop :=
  ∃ earlier later, whole = earlier ++ piece ++ later

private theorem SectionOf.simple {whole piece : List V} (sectionOf : SectionOf whole piece)
    (simple : whole.Nodup) : piece.Nodup := by
  obtain ⟨earlier, later, rfl⟩ := sectionOf
  exact ((List.sublist_append_right earlier piece).trans
    (List.sublist_append_left _ later)).nodup simple

private theorem tail_boundary_starts {s x : V} {after : List V} {mark : Bool}
    (ends : Before g condition s x after.reverse mark) :
    ∃ later, after ++ [s] = x :: later := by
  generalize same : after.reverse = reversed at ends
  cases ends with
  | atEndpoint _ =>
    have empty : after = [] := by
      have reverse := congrArg List.reverse same
      simpa only [List.reverse_reverse, List.reverse_nil] using reverse
    exact ⟨[], by simp [empty]⟩
  | atInterior left turn =>
    rename_i start incoming earlier
    have goesOn := congrArg List.reverse same
    rw [List.reverse_reverse, List.reverse_append, List.reverse_singleton, List.singleton_append] at goesOn
    exact ⟨earlier.reverse ++ [s], goesOn ▸ rfl⟩

private theorem flip {x y : V} {i j : Bool} (edge : markedEdge g x i y j) :
    markedEdge g y j x i := by
  rcases edge with ⟨rfl, rfl, direct⟩ | ⟨rfl, rfl, reverse⟩ | ⟨rfl, rfl, spouses⟩
  · exact .inr (.inl ⟨rfl, rfl, direct⟩)
  · exact .inl ⟨rfl, rfl, reverse⟩
  · exact .inr (.inr ⟨rfl, rfl, spouses.elim Or.inr Or.inl⟩)

private theorem adj_of_edge {x y : V} {i j : Bool} (edge : markedEdge g x i y j) :
    GraphAdj g x y := by
  rcases edge with ⟨_, _, direct⟩ | ⟨_, _, reverse⟩ | ⟨_, _, spouses⟩
  · exact .inl direct
  · exact .inr (.inl reverse)
  · exact .inr (.inr spouses)

private theorem cannot_parent_across_head (mag : BaseMAG g)
    {source current target : V} {mark : Bool}
    (incident : markedEdge g source mark current true) (parent : g.directed current target) :
    ¬ g.directed target source := by
  intro reversed
  have reaches : Ancestor g.directed current source := .tail (.tail (.refl _) parent) reversed
  rcases incident with ⟨_, _, arrow⟩ | ⟨_, impossible, _⟩ | ⟨_, _, spouse⟩
  · exact mag.acyclic _ _ arrow reaches
  · cases impossible
  · exact (mag.ancestral source current spouse).2 reaches

private theorem conditioned_collider {x : V} (inCondition : condition x) :
    ActiveAt g condition x true true :=
  ⟨fun _ => ⟨x, inCondition, .refl x⟩, fun notBoth => (notBoth ⟨rfl, rfl⟩).elim⟩

abbrev ConditionedParent (g : Diagram V) (condition : V → Prop) (y : V)
    (x : V) (i j : Bool) : Prop :=
  ParentCollider g y x i j ∧ condition x

private theorem conditioned_parent_walk_active {y c b : V} {i j : Bool} {between : List V}
    (path : MixedWalk g (ConditionedParent g condition y) c i b j between) :
    MixedWalk g (ActiveAt g condition) c i b j between :=
  by
  apply path.mapInterior
  intro _ _ _ _ accepted
  obtain ⟨⟨rfl, rfl, _⟩, inCondition⟩ := accepted
  exact conditioned_collider inCondition

private theorem nonempty_as_snoc {A : Type} {xs : List A} (nonempty : xs ≠ []) :
    ∃ front last, xs = front ++ [last] := by
  induction xs with
  | nil => exact (nonempty rfl).elim
  | cons head tail ih =>
    by_cases tailEmpty : tail = []
    · subst tail
      exact ⟨[], head, rfl⟩
    · obtain ⟨front, last, shape⟩ := ih tailEmpty
      exact ⟨head :: front, last, congrArg (List.cons head) shape⟩

private theorem reverse_headD_push {A : Type} (first alternate : A) (between : List A) :
    (first :: between).reverse.headD alternate = between.reverse.headD first := by
  rw [List.reverse_cons]
  cases between.reverse <;> rfl

private theorem make_discriminating_section {x c b y : V} {around between : List V}
    {i j k l : Bool} (upstream : markedEdge g x i c true) (inCondition : condition c)
    (parent : g.directed c y)
    (run : MixedWalk g (ConditionedParent g condition y) c true b j between)
    (downstream : markedEdge g b k y l) (absent : ¬ GraphAdj g x y)
    (piece : SectionOf around (x :: c :: (between ++ [b, y]))) (simple : around.Nodup) :
    ∃ before earlier, before = between.reverse.headD c ∧ Discriminates g x before b y earlier ∧
      SectionOf around (x :: (earlier ++ [before, b, y])) := by
  obtain ⟨earlier, before, shape⟩ := nonempty_as_snoc (xs := c :: between) (by simp)
  have rel : x :: c :: (between ++ [b, y]) = x :: (earlier ++ [before, b, y]) := by
    have same := congrArg (· ++ [b, y]) shape
    simpa only [List.cons_append, List.append_assoc, List.singleton_append, List.nil_append] using congrArg (List.cons x) same
  have originalPrefix : MixedWalk g (ConditionedParent g condition y) x i b j (c :: between) :=
    .prepend upstream ⟨⟨rfl, rfl, parent⟩, inCondition⟩ run
  have routes : MixedWalk g (ParentCollider g y) x i b j (earlier ++ [before]) :=
    shape ▸ originalPrefix.mapInterior (fun _ _ _ _ okay => okay.1)
  have retained : SectionOf around (x :: (earlier ++ [before, b, y])) := rel ▸ piece
  have lastParent : before = between.reverse.headD c := by
    have ends := congrArg (fun vertices : List V => vertices.reverse.headD c) shape
    rw [reverse_headD_push] at ends
    simpa only [List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.headD_cons] using ends.symm
  exact ⟨before, earlier, lastParent,
    ⟨retained.simple simple, absent, ⟨i, j, routes⟩, adj_of_edge downstream⟩, retained⟩

/-- Given one side of the shielded triple as a conditioned collider parent,
step back to the first vertex outside the parent run. It is nonadjacent to
the opposite end, and the piece yields a discriminating path. -/
theorem conditioned_parent_run_discriminates (mag : BaseMAG g)
    {s t c b y : V} {revpre between later : List V}
    {leftMark atB onward arrival : Bool}
    (preceding : MixedWalk g (ActiveAt g condition) c true s leftMark revpre)
    (inCondition : condition c) (parent : g.directed c y)
    (run : MixedWalk g (ConditionedParent g condition y) c true b atB between)
    (center : ActiveAt g condition b atB onward) (lastEdge : markedEdge g b onward y arrival)
    (right : Before g condition t y later.reverse arrival)
    (least : MinimalActive g condition s t (revpre.reverse ++ c :: (between ++ b :: later))) :
    ∃ source before earlier, before = between.reverse.headD c ∧ Discriminates g source before b y earlier ∧
      SectionOf (s :: ((revpre.reverse ++ c :: (between ++ b :: later)) ++ [t]))
        (source :: (earlier ++ [before, b, y])) := by
  classical
  have tail : ∃ rest, later ++ [t] = y :: rest := tail_boundary_starts right
  obtain ⟨endRest, tailShape⟩ := tail
  generalize count : revpre.length = length
  induction length using Nat.strongRecOn generalizing c revpre between leftMark atB with
  | ind length shorter =>
    cases preceding with
    | edge back =>
      have front := flip back
      have approach : MixedWalk g (ActiveAt g condition) s leftMark y arrival
          (c :: (between ++ [b])) :=
        .prepend front (conditioned_collider inCondition)
          ((conditioned_parent_walk_active run).join center (.edge lastEdge))
      have absent : ¬ GraphAdj g s y := by
        intro adjacent
        have minima : MinimalActive g condition s t ([] ++ (c :: (between ++ [b])) ++ later) := by
          simpa only [List.nil_append, List.reverse_nil, List.cons_append, List.append_assoc, List.singleton_append, List.nil_append] using least
        rcases shortcut_requires_conditioned_collider_parent mag minima (.atEndpoint s leftMark)
            approach right (by simp) adjacent with beforeBad | afterBad
        · obtain ⟨earlier, _, impossible, _, _, _⟩ := beforeBad.1
          have impossibleLength := congrArg List.length impossible
          simp at impossibleLength
        · exact cannot_parent_across_head mag front parent afterBad.2
      have piece : SectionOf (s :: (([].reverse ++ c :: (between ++ b :: later)) ++ [t]))
          (s :: c :: (between ++ [b, y])) := by
        refine ⟨[], endRest, ?_⟩
        simpa only [List.nil_append, List.reverse_nil, List.cons_append, List.append_assoc, List.singleton_append, List.nil_append]
          using congrArg (fun rest => s :: c :: (between ++ b :: rest)) tailShape
      obtain ⟨before, earlier, lastParent, witness, retained⟩ :=
        make_discriminating_section front inCondition parent run lastEdge absent piece least.simple
      exact ⟨s, before, earlier, lastParent, witness, retained⟩
    | prepend back turn earlier =>
      rename_i d incoming outgoing rest
      have front := flip back
      have approach : MixedWalk g (ActiveAt g condition) d incoming y arrival
          (c :: (between ++ [b])) :=
        .prepend front (conditioned_collider inCondition)
          ((conditioned_parent_walk_active run).join center (.edge lastEdge))
      have leftSide : Before g condition s d (rest.reverse ++ [d]) incoming := by
        have activeTurn : ActiveAt g condition d outgoing incoming :=
          ⟨fun both => turn.1 ⟨both.2, both.1⟩, fun missing => turn.2 (fun both => missing ⟨both.2, both.1⟩)⟩
        exact .atInterior earlier.reverse_active activeTurn
      by_cases adjacent : GraphAdj g d y
      · have minima : MinimalActive g condition s t
            ((rest.reverse ++ [d]) ++ (c :: (between ++ [b])) ++ later) := by
          simpa only [List.reverse_cons, List.cons_append, List.append_assoc, List.singleton_append, List.nil_append] using least
        rcases shortcut_requires_conditioned_collider_parent mag minima leftSide approach right
            (by simp) adjacent with beforeBad | afterBad
        · obtain ⟨_, _, _, _, rfl, newCondition⟩ := beforeBad.1
          have newParent := beforeBad.2
          have newOutgoing : outgoing = true := by
            cases outgoing
            · exact (turn.2 (by simp) newCondition).elim
            · rfl
          subst outgoing
          have newRun : MixedWalk g (ConditionedParent g condition y) d true b atB (c :: between) :=
            .prepend front ⟨⟨rfl, rfl, parent⟩, inCondition⟩ run
          have smaller : rest.length < length := by rw [← count]; simp
          have moved := shorter rest.length smaller (c := d) (revpre := rest)
            (between := c :: between) earlier newCondition newParent newRun center
            (by simpa only [List.reverse_cons, List.cons_append, List.append_assoc, List.singleton_append, List.nil_append] using least) rfl
          rw [reverse_headD_push] at moved
          simpa only [List.reverse_cons, List.cons_append,
            List.append_assoc, List.singleton_append, List.nil_append] using moved
        · exact (cannot_parent_across_head mag front parent afterBad.2).elim
      · have piece : SectionOf
            (s :: (((d :: rest).reverse ++ c :: (between ++ b :: later)) ++ [t]))
            (d :: c :: (between ++ [b, y])) := by
          refine ⟨s :: rest.reverse, endRest, ?_⟩
          simpa only [List.reverse_cons, List.cons_append, List.append_assoc, List.singleton_append, List.nil_append]
            using congrArg (fun rest' => s :: (rest.reverse ++ d :: c :: (between ++ b :: rest'))) tailShape
        obtain ⟨before, earlier', lastParent, witness, retained⟩ :=
          make_discriminating_section front inCondition parent run lastEdge adjacent piece least.simple
        exact ⟨d, before, earlier', lastParent, witness, retained⟩

private theorem reversed_minimal {s t : V} {inside : List V}
    (least : MinimalActive g condition s t inside) :
    MinimalActive g condition t s inside.reverse := by
  have back := List.pairwise_reverse.mpr (least.simple.imp (fun distinct => Ne.symm distinct))
  refine ⟨?_, ?_, ?_⟩
  · simpa only [List.reverse_cons, List.reverse_append, List.reverse_nil, List.append_assoc,
      List.singleton_append, List.nil_append, List.cons_append, List.Nodup] using back
  · obtain ⟨i, j, active⟩ := least.active
    exact ⟨j, i, active.reverse_active⟩
  · intro short i j sublist smaller path
    have insideSame : short.reverse.Sublist inside := by simpa only [List.reverse_reverse] using sublist.reverse
    have strict : short.reverse.length < inside.length := by simpa only [List.length_reverse] using smaller
    exact least.minimum _ j i insideSame strict path.reverse_active

private theorem one_side_shielded {s t x b y : V} {before after : List V}
    {leave reach : Bool} (mag : BaseMAG g)
    (least : MinimalActive g condition s t (before ++ [b] ++ after))
    (conditioned : ConditionedColliderBefore g condition s x before leave)
    (parent : g.directed x y)
    (oneStep : MixedWalk g (ActiveAt g condition) x leave y reach [b])
    (right : Before g condition t y after.reverse reach) :
    ∃ source earlier, Discriminates g source x b y earlier ∧
      SectionOf (s :: ((before ++ [b] ++ after) ++ [t]))
        (source :: (earlier ++ [x, b, y])) := by
  obtain ⟨prior, firstMark, shape, preceding, rfl, selected⟩ := conditioned
  subst before
  cases oneStep with
  | prepend firstEdge atB remainder =>
    cases remainder with
    | edge lastEdge =>
      have minima : MinimalActive g condition s t (prior.reverse.reverse ++ x :: ([] ++ b :: after)) := by
        simpa only [List.reverse_reverse, List.append_assoc, List.singleton_append, List.nil_append,
          List.cons_append] using least
      obtain ⟨source, last, earlier, same, route, part⟩ :=
        conditioned_parent_run_discriminates mag preceding.reverse_active selected parent
          (.edge firstEdge) atB lastEdge right minima
      change last = x at same
      subst last
      exact ⟨source, earlier, route, by
        simpa only [List.reverse_reverse, List.append_assoc, List.singleton_append, List.nil_append,
          List.cons_append] using part⟩

/-- A shielded consecutive triple on a minimal active path has a
discriminating section in one of the two directions. The prefix and suffix
record their actual turns so the two positional cuts are explicit. -/
theorem minimal_shielded_triple_has_discriminating_section {s t x b y : V}
    {before after : List V} {leave reach : Bool} (mag : BaseMAG g)
    (least : MinimalActive g condition s t (before ++ [b] ++ after))
    (left : Before g condition s x before leave)
    (center : MixedWalk g (ActiveAt g condition) x leave y reach [b])
    (right : Before g condition t y after.reverse reach)
    (shield : GraphAdj g x y) :
    (∃ source earlier, Discriminates g source x b y earlier ∧
      SectionOf (s :: ((before ++ [b] ++ after) ++ [t])) (source :: (earlier ++ [x, b, y]))) ∨
    (∃ source earlier, Discriminates g source y b x earlier ∧
      SectionOf (s :: ((before ++ [b] ++ after) ++ [t])).reverse (source :: (earlier ++ [y, b, x]))) := by
  rcases shortcut_requires_conditioned_collider_parent mag least left center right (by simp) shield with
    ⟨conditioned, parent⟩ | ⟨conditioned, parent⟩
  · exact .inl (one_side_shielded mag least conditioned parent center right)
  · have reverseLeast : MinimalActive g condition t s (after.reverse ++ [b] ++ before.reverse) := by
      simpa only [List.reverse_append, List.reverse_singleton, List.append_assoc] using reversed_minimal least
    have reverseCenter : MixedWalk g (ActiveAt g condition) y reach x leave [b] := by
      simpa only [List.reverse_singleton] using center.reverse_active
    have finalRight : Before g condition s x before.reverse.reverse leave := by
      simpa only [List.reverse_reverse] using left
    obtain ⟨source, earlier, witness, belongs⟩ :=
      one_side_shielded mag reverseLeast conditioned parent reverseCenter finalRight
    exact .inr ⟨source, earlier, witness, by
      simpa only [List.reverse_cons, List.reverse_append, List.reverse_nil, List.append_assoc,
        List.singleton_append, List.nil_append, List.cons_append] using belongs⟩

#print axioms conditioned_parent_run_discriminates
#print axioms minimal_shielded_triple_has_discriminating_section

end CtfLean.MinimalDiscrimination
