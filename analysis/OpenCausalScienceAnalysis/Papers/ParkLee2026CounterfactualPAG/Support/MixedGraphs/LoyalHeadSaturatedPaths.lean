import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.LoyalCirclePaths

/-! Reduction of inducing paths in a loyal completion to the graph
containing precisely the edges with invariant arrowheads. -/

namespace CtfLean.LoyalHeadSaturatedPaths

open BowDownward LatentProjection MaximalProjectionCompletion MSeparation
open LEGMarkEquivalence LoyalMAGCompletion InvariantMarkBalance InvariantUnshieldedColliders
open LoyalCirclePaths ShortestDirectedRoutes

variable {V : Type} {base circle : Diagram V}

/-- The no-selection tail augmentation, with circle-circle edges omitted. -/
def headSaturated (base : Diagram V) : Diagram V :=
  completeWith base ⟨fun _ _ => False, fun _ _ => False⟩

private theorem saturated_arrow_of_fixed {x y : V}
    (arrow : (completeWith base circle).directed x y) (fixed : InvariantHead base x y) :
    (headSaturated base).directed x y := by
  rcases arrow.2 with heads | marks
  · exact ⟨arrow.1, .inl heads⟩
  · exact (marks.1.1 fixed).elim

private theorem spouse_heads {x y : V} (pair : Spouses (completeWith base circle) x y) :
    InvariantHead base x y ∧ InvariantHead base y x :=
  pair.elim And.right (fun p => ⟨p.2.2, p.2.1⟩)

private theorem spouse_in_saturated {x y : V} (pair : Spouses (completeWith base circle) x y) :
    Spouses (headSaturated base) x y := pair

private theorem spouse_symm {g : Diagram V} {x y : V} (pair : Spouses g x y) : Spouses g y x :=
  pair.elim Or.inr Or.inl

private theorem suffix_shortest {g : Diagram V} {condition : V → Prop} {x y t : V} {rest : List V}
    (route : ShortestTo g condition x (y :: rest) t) (first : g.directed x y)
    (suffix : DirectedRoute g.directed y rest t) : ShortestTo g condition y rest t := by
  refine ⟨suffix, route.target, ?_⟩
  intro other last path within
  exact Nat.le_of_succ_le_succ (route.minimum (y :: other) last (.step first path) within)

private theorem fixed_route_after_fixed_head (mag : BaseMAG base) (balance : InvariantHeadBalance base)
    (acyclic : Acyclic (completeWith base circle))
    (ancestral : ∀ x y, Spouses (completeWith base circle) x y →
      ¬ Ancestor (completeWith base circle).directed x y ∧
      ¬ Ancestor (completeWith base circle).directed y x)
    (sameSkeleton : ∀ x y, GraphAdj base x y ↔ GraphAdj (completeWith base circle) x y)
    {condition : V → Prop} {x y t : V} {rest : List V}
    (minimum : ShortestTo (completeWith base circle) condition x (y :: rest) t)
    (first : (completeWith base circle).directed x y) (fixed : InvariantHead base x y)
    (suffix : DirectedRoute (completeWith base circle).directed y rest t) :
    DirectedRoute (headSaturated base).directed x (y :: rest) t := by
  induction suffix generalizing x with
  | here => exact .step (saturated_arrow_of_fixed first fixed) (.here _)
  | @step middle next remaining last second following ih =>
    have nextFixed : InvariantHead base middle next := by
      rcases second.2 with fixedHeads | newArrow
      · exact fixedHeads.1
      · have skip := invariant_head_circle_arrow_shortcut balance acyclic ancestral sameSkeleton mag
          first second fixed newArrow.1
        have short := minimum.minimum (next :: remaining) last (.step skip following) minimum.target
        simp only [List.length_cons] at short
        omega
    exact .step (saturated_arrow_of_fixed first fixed)
      (ih (suffix_shortest minimum first (.step second following)) second nextFixed)

private theorem move_spouse_across_arrow (mag : BaseMAG base) (balance : InvariantHeadBalance base)
    (acyclic : Acyclic (completeWith base circle))
    (ancestral : ∀ x y, Spouses (completeWith base circle) x y →
      ¬ Ancestor (completeWith base circle).directed x y ∧
      ¬ Ancestor (completeWith base circle).directed y x)
    {left x y : V} (paired : Spouses (completeWith base circle) left x)
    (arrow : (completeWith base circle).directed x y) (marks : CirclePair base x y) :
    Spouses (completeWith base circle) left y := by
  have distinct : left ≠ x := fun equal => (ancestral left x paired).1 (equal ▸ .refl left)
  have nextDistinct : x ≠ y := fun equal => acyclic arrow (equal ▸ .refl x)
  have leftDistinct : left ≠ y := by
    intro equal
    subst left
    exact (ancestral y x paired).2 (.tail (.refl x) arrow)
  have originals := spouse_heads paired
  obtain ⟨head, opposite⟩ := invariant_spouse_propagates_across_circle mag balance distinct nextDistinct
    leftDistinct originals.1 originals.2 marks arrow.1
  have adjacent : GraphAdj base left y := (head base mag (fun _ _ _ _ _ _ => Iff.rfl)).elim
    Or.inl (fun e => .inr (.inr e))
  exact .inl ⟨adjacent, head, opposite⟩

/-- Move an interior collider along its shortest directed route until the
remaining route uses invariant heads while retaining both spouse edges. -/
theorem collider_can_use_saturated_ancestry (mag : BaseMAG base) (balance : InvariantHeadBalance base)
    (acyclic : Acyclic (completeWith base circle))
    (ancestral : ∀ x y, Spouses (completeWith base circle) x y →
      ¬ Ancestor (completeWith base circle).directed x y ∧
      ¬ Ancestor (completeWith base circle).directed y x)
    (sameSkeleton : ∀ x y, GraphAdj base x y ↔ GraphAdj (completeWith base circle) x y)
    {condition : V → Prop} {left x right : V}
    (leftSpouse : Spouses (completeWith base circle) left x)
    (rightSpouse : Spouses (completeWith base circle) x right)
    (ancestor : AncestorOfCondition (completeWith base circle) condition x) :
    ∃ moved, Spouses (completeWith base circle) left moved ∧
      Spouses (completeWith base circle) moved right ∧ AncestorOfCondition (headSaturated base) condition moved := by
  obtain ⟨after, last, shortest⟩ := shortest_directed_route_exists condition ancestor
  clear ancestor
  have route := shortest.route
  induction route with
  | here x => exact ⟨x, leftSpouse, rightSpouse, x, shortest.target, .refl x⟩
  | @step x y rest t first remaining ih =>
    rcases first.2 with fixed | circleArrow
    · exact ⟨x, leftSpouse, rightSpouse, t, shortest.target,
        (fixed_route_after_fixed_head mag balance acyclic ancestral sameSkeleton
          shortest first fixed.1 remaining).ancestor⟩
    · exact ih (move_spouse_across_arrow mag balance acyclic ancestral leftSpouse first circleArrow.1)
        (spouse_symm (move_spouse_across_arrow mag balance acyclic ancestral
          (spouse_symm rightSpouse) first circleArrow.1)) (suffix_shortest shortest first remaining)

private def EndpointAncestor (g : Diagram V) (s t x : V) : Prop :=
  Ancestor g.directed x s ∨ Ancestor g.directed x t

private theorem ancestor_condition_of_endpoint {g : Diagram V} {s t x : V}
    (reaches : EndpointAncestor g s t x) : AncestorOfCondition g (fun p => p = s ∨ p = t) x :=
  reaches.elim (fun e => ⟨s, .inl rfl, e⟩) (fun e => ⟨t, .inr rfl, e⟩)

private theorem endpoint_of_ancestor_condition {g : Diagram V} {s t x : V}
    (reaches : AncestorOfCondition g (fun p => p = s ∨ p = t) x) : EndpointAncestor g s t x := by
  obtain ⟨stop, rfl | rfl, route⟩ := reaches
  · exact .inl route
  · exact .inr route

private theorem head_forbids_ancestry {g : Diagram V}
    (acyclic : Acyclic g)
    (ancestral : ∀ x y, Spouses g x y → ¬ Ancestor g.directed x y ∧ ¬ Ancestor g.directed y x)
    {x y : V} {a : Bool} (edge : markedEdge g x a y true) : ¬ Ancestor g.directed y x := by
  rcases edge with ⟨_, _, arrow⟩ | ⟨_, impossible, _⟩ | ⟨_, _, pair⟩
  · exact acyclic arrow
  · cases impossible
  · exact (ancestral _ _ pair).2

private theorem last_head_forbids_ancestry {g : Diagram V}
    (acyclic : Acyclic g)
    (ancestral : ∀ x y, Spouses g x y → ¬ Ancestor g.directed x y ∧ ¬ Ancestor g.directed y x)
    {s t x last : V} {firstMark lastMark : Bool} {rest : List V}
    (walk : ColliderWalk g (EndpointAncestor g s t) x firstMark last lastMark rest)
    (reaches : EndpointAncestor g s t x) (forward : Ancestor g.directed s t)
    (atStart : firstMark = true) (atEnd : last = t) : False := by
  induction walk with
  | single edge =>
    cases atStart
    cases atEnd
    have toTarget := reaches.elim (fun route => ancestor_trans route forward) id
    exact head_forbids_ancestry acyclic ancestral (ScoredActiveSplices.flip_marked_edge edge) toTarget
  | prepend _ ok _ ih => exact ih ok rfl atEnd

private theorem inducing_walk_has_head_at_source {g : Diagram V}
    (acyclic : Acyclic g)
    (ancestral : ∀ x y, Spouses g x y → ¬ Ancestor g.directed x y ∧ ¬ Ancestor g.directed y x)
    {s t : V} {a b : Bool} {inside : List V}
    (walk : ColliderWalk g (EndpointAncestor g s t) s a t b inside) (nonempty : inside ≠ []) : a = true := by
  cases a with
  | true => rfl
  | false =>
    cases walk with
    | single => exact (nonempty rfl).elim
    | @prepend s _ x t b rest edge ok later =>
      have forward : g.directed s x := by
        rcases edge with ⟨_, _, arrow⟩ | ⟨impossible, _, _⟩ | ⟨impossible, _, _⟩
        · exact arrow
        · cases impossible
        · cases impossible
      have reaches : Ancestor g.directed x t := ok.resolve_left (acyclic forward)
      exact (last_head_forbids_ancestry acyclic ancestral later ok
        (ancestor_trans (.tail (.refl s) forward) reaches) rfl rfl).elim

private theorem walk_map_condition {g : Diagram V} {ok new : V → Prop}
    {a b : Bool} {s t : V} {inside : List V} (walk : ColliderWalk g ok s a t b inside)
    (implies : ∀ x, ok x → new x) : ColliderWalk g new s a t b inside := by
  induction walk with
  | single edge => exact .single edge
  | prepend edge allowed _ ih => exact .prepend edge (implies _ allowed) ih

private theorem path_to_walk {g : Diagram V} {ok : V → Prop} {a b : Bool} {s t : V} {inside : List V}
    (path : ColliderPath g ok s a t b inside) : ColliderWalk g ok s a t b inside := by
  induction path with
  | single _ edge => exact .single edge
  | prepend _ _ _ edge allowed _ ih => exact .prepend edge allowed ih

private inductive SpouseWalk (g : Diagram V) (ok : V → Prop) : V → V → Prop
  | single : Spouses g x y → SpouseWalk g ok x y
  | prepend : Spouses g x y → ok y → SpouseWalk g ok y z → SpouseWalk g ok x z

private theorem spouse_walk_of_collider_walk {g : Diagram V} {ok : V → Prop} {s t : V}
    {inside : List V} {first last : Bool}
    (walk : ColliderWalk g ok s first t last inside) (atStart : first = true) (atEnd : last = true) :
    SpouseWalk g ok s t := by
  have pair {x y : V} (edge : markedEdge g x true y true) : Spouses g x y := by
    rcases edge with ⟨no, _, _⟩ | ⟨_, no, _⟩ | ⟨_, _, spouse⟩
    · cases no
    · cases no
    · exact spouse
  induction walk with
  | single edge =>
    cases atStart
    cases atEnd
    exact .single (pair edge)
  | prepend edge ok _ ih => exact .prepend (pair (atStart ▸ edge)) ok (ih rfl atEnd)

private theorem collider_walk_of_spouse_walk {g : Diagram V} {ok : V → Prop} {s t : V}
    (walk : SpouseWalk g ok s t) : ∃ inside, ColliderWalk g ok s true t true inside := by
  induction walk with
  | single pair => exact ⟨[], .single (.inr (.inr ⟨rfl, rfl, pair⟩))⟩
  | prepend pair justified _ ih =>
    obtain ⟨inside, later⟩ := ih
    exact ⟨_ :: inside, .prepend (.inr (.inr ⟨rfl, rfl, pair⟩)) justified later⟩

private theorem saturated_spouse_walk (mag : BaseMAG base) (balance : InvariantHeadBalance base)
    (acyclic : Acyclic (completeWith base circle))
    (ancestral : ∀ x y, Spouses (completeWith base circle) x y →
      ¬ Ancestor (completeWith base circle).directed x y ∧
      ¬ Ancestor (completeWith base circle).directed y x)
    (sameSkeleton : ∀ x y, GraphAdj base x y ↔ GraphAdj (completeWith base circle) x y)
    {s t : V} (walk : SpouseWalk (completeWith base circle) (EndpointAncestor (completeWith base circle) s t) s t) :
    SpouseWalk (headSaturated base) (EndpointAncestor (headSaturated base) s t) s t := by
  have move {left middle right : V} (incoming : Spouses (completeWith base circle) left middle)
      (outgoing : Spouses (completeWith base circle) middle right)
      (reaches : EndpointAncestor (completeWith base circle) s t middle) :
      ∃ y, Spouses (completeWith base circle) left y ∧ Spouses (completeWith base circle) y right ∧
        EndpointAncestor (headSaturated base) s t y := by
    obtain ⟨y, first, last, new⟩ := collider_can_use_saturated_ancestry mag balance acyclic ancestral
      sameSkeleton incoming outgoing (ancestor_condition_of_endpoint reaches)
    exact ⟨y, first, last, endpoint_of_ancestor_condition new⟩
  have fromInterior {x last : V} (remainder : SpouseWalk (completeWith base circle)
      (EndpointAncestor (completeWith base circle) s t) x last) :
      ∀ left, Spouses (completeWith base circle) left x → EndpointAncestor (completeWith base circle) s t x →
        SpouseWalk (headSaturated base) (EndpointAncestor (headSaturated base) s t) left last := by
    induction remainder with
    | single outgoing =>
      intro left incoming reaches
      obtain ⟨_, first, final, same⟩ := move incoming outgoing reaches
      exact .prepend (spouse_in_saturated first) same (.single (spouse_in_saturated final))
    | prepend outgoing permitted _ ih =>
      intro left incoming reaches
      obtain ⟨y, first, final, same⟩ := move incoming outgoing reaches
      exact .prepend (spouse_in_saturated first) same (ih y final permitted)
  cases walk with
  | single pair => exact .single (spouse_in_saturated pair)
  | prepend first allowed later => exact fromInterior later s first allowed

/-- A nonadjacent inducing path in a completed graph would already occur
in the no-selection tail augmentation. -/
theorem loyal_completion_inducing_reduces_to_head_saturated (mag : BaseMAG base)
    (balance : InvariantHeadBalance base)
    (acyclic : Acyclic (completeWith base circle))
    (ancestral : ∀ x y, Spouses (completeWith base circle) x y →
      ¬ Ancestor (completeWith base circle).directed x y ∧
      ¬ Ancestor (completeWith base circle).directed y x)
    (sameSkeleton : ∀ x y, GraphAdj base x y ↔ GraphAdj (completeWith base circle) x y)
    {s t : V} (nonadjacent : ¬ GraphAdj base s t)
    (inducing : projectedAdj (completeWith base circle) s t) : projectedAdj (headSaturated base) s t := by
  obtain ⟨first, last, inside, path⟩ := inducing
  have distinct : s ≠ t := by cases path with
    | single apart _ => exact apart
    | prepend _ apart _ _ _ _ => exact apart
  have nonempty : inside ≠ [] := by
    intro empty
    subst inside
    cases path with
    | single _ edge =>
      apply nonadjacent ((sameSkeleton s t).mpr ?_)
      rcases edge with ⟨_, _, forward⟩ | ⟨_, _, reverse⟩ | ⟨_, _, pair⟩
      · exact .inl forward
      · exact .inr (.inl reverse)
      · exact .inr (.inr pair)
  have walk := path_to_walk path
  have begins := inducing_walk_has_head_at_source acyclic ancestral walk nonempty
  have reversed := walk_map_condition walk.reverse (fun _ e => e.elim Or.inr Or.inl :
    ∀ x, EndpointAncestor (completeWith base circle) s t x → EndpointAncestor (completeWith base circle) t s x)
  have ends := inducing_walk_has_head_at_source acyclic ancestral reversed
    (fun empty => nonempty (List.reverse_eq_nil_iff.mp empty))
  have allSpouses := spouse_walk_of_collider_walk walk begins ends
  obtain ⟨_, saturated⟩ := collider_walk_of_spouse_walk
    (saturated_spouse_walk mag balance acyclic ancestral sameSkeleton allSpouses)
  obtain ⟨_, _, _, simplified, _, _⟩ := simplify_collider_walk saturated distinct
  exact ⟨_, _, _, simplified⟩

#print axioms collider_can_use_saturated_ancestry
#print axioms loyal_completion_inducing_reduces_to_head_saturated

end CtfLean.LoyalHeadSaturatedPaths
