import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RecordedCompletionAncestry

/-! Inducing paths transport to the raw head-augmented subgraph. -/

namespace CtfLean.RecordedCompletionPaths

open BowDownward LatentProjection MaximalProjectionCompletion MSeparation
open LEGMarkEquivalence LEGMarkSelection ShortestDirectedRoutes
open OrientationRuleRun OrientationRuleSaturation SaturatedMarkDiscrimination RecordedHeadBalanceCases
open RecordedCircleCompletion RecordedCompletionAncestry

variable {V : Type} {base circle : Diagram V} {marks : Marks V}

def recordedHeadAugment (base : Diagram V) (marks : Marks V) : Diagram V :=
  completeRecorded base marks ⟨fun _ _ => False, fun _ _ => False⟩

private theorem flip_adj {g : Diagram V} {x y : V} (edge : GraphAdj g x y) : GraphAdj g y x :=
  edge.elim (fun direct => .inr (.inl direct)) fun r =>
    r.elim Or.inl (fun pair => .inr (.inr (pair.elim Or.inr Or.inl)))

private theorem head_adj {g : Diagram V} {x y : V} (head : HeadInto g x y) : GraphAdj g x y :=
  head.elim Or.inl (fun pair => .inr (.inr pair))

private theorem saturated_arrow_of_fixed {x y : V}
    (arrow : (completeRecorded base marks circle).directed x y) (fixed : marks.heads x y) :
    (recordedHeadAugment base marks).directed x y := by
  rcases arrow.2 with heads | narrow
  · exact ⟨arrow.1,.inl heads⟩
  · exact (narrow.1.1 fixed).elim

private theorem spouse_heads {x y : V} (pair : Spouses (completeRecorded base marks circle) x y) :
    marks.heads x y ∧ marks.heads y x :=
  pair.elim And.right (fun p => ⟨p.2.2,p.2.1⟩)

private theorem spouse_in_saturated {x y : V} (pair : Spouses (completeRecorded base marks circle) x y) :
    Spouses (recordedHeadAugment base marks) x y := pair

private theorem spouse_symm {g : Diagram V} {x y : V} (pair : Spouses g x y) : Spouses g y x :=
  pair.elim Or.inr Or.inl

private theorem suffix_shortest {g : Diagram V} {condition : V → Prop} {x y t : V} {rest : List V}
    (route : ShortestTo g condition x (y :: rest) t) (first : g.directed x y)
    (suffix : DirectedRoute g.directed y rest t) : ShortestTo g condition y rest t := by
  refine ⟨suffix,route.target,?_⟩
  intro other last path within
  exact Nat.le_of_succ_le_succ (route.minimum (y :: other) last (.step first path) within)

private theorem fixed_route_after_fixed_head (mag : BaseMAG base) (run : OrientationRun base marks)
    (balance : RecordedHeadBalance base marks)
    (acyclic : Acyclic (completeRecorded base marks circle))
    (ancestral : ∀ x y, Spouses (completeRecorded base marks circle) x y →
      ¬ Ancestor (completeRecorded base marks circle).directed x y ∧
      ¬ Ancestor (completeRecorded base marks circle).directed y x)
    (sameSkeleton : ∀ x y, GraphAdj base x y ↔ GraphAdj (completeRecorded base marks circle) x y)
    {condition : V → Prop} {x y t : V} {rest : List V}
    (minimum : ShortestTo (completeRecorded base marks circle) condition x (y :: rest) t)
    (first : (completeRecorded base marks circle).directed x y) (fixed : marks.heads x y)
    (suffix : DirectedRoute (completeRecorded base marks circle).directed y rest t) :
    DirectedRoute (recordedHeadAugment base marks).directed x (y :: rest) t := by
  induction suffix generalizing x with
  | here => exact .step (saturated_arrow_of_fixed first fixed) (.here _)
  | @step y z remaining last second following ih =>
    have nextFixed : marks.heads y z := by
      rcases second.2 with older | narrow
      · exact older.1
      · have different : x ≠ z := by
          intro eq
          subst z
          exact acyclic first (.tail (.refl y) second)
        have new := balance x y z different fixed second.1 ((pair_of_circles_iff run y z).mp narrow.1).2
        have chord := head_adj ((orientation_run_respects_marks mag run).heads _ _ new)
        have reaches : Ancestor (completeRecorded base marks circle).directed x z :=
          .tail (.tail (.refl x) first) second
        have skip : (completeRecorded base marks circle).directed x z := by
          rcases (sameSkeleton x z).mp chord with direct | reverse | pair
          · exact direct
          · exact (acyclic reverse reaches).elim
          · exact ((ancestral _ _ pair).1 reaches).elim
        have shortened := minimum.minimum (z :: remaining) last (.step skip following) minimum.target
        simp only [List.length_cons] at shortened
        omega
    exact .step (saturated_arrow_of_fixed first fixed)
      (ih (suffix_shortest minimum first (.step second following)) second nextFixed)

private theorem move_spouse_across_arrow (mag : BaseMAG base) (run : OrientationRun base marks)
    (sat : Saturated base marks) (balance : RecordedHeadBalance base marks)
    (ancestral : ∀ x y, Spouses (completeRecorded base marks circle) x y →
      ¬ Ancestor (completeRecorded base marks circle).directed x y ∧
      ¬ Ancestor (completeRecorded base marks circle).directed y x)
    {left x y : V} (paired : Spouses (completeRecorded base marks circle) left x)
    (arrow : (completeRecorded base marks circle).directed x y) (both : BothCircles marks x y) :
    Spouses (completeRecorded base marks circle) left y := by
  have other : left ≠ y := by
    intro equal
    subst left
    exact (ancestral y x paired).2 (.tail (.refl x) arrow)
  have circles := (pair_of_circles_iff run x y).mp both
  have old := spouse_heads paired
  have towardY := balance left x y other old.1 arrow.1 circles.2
  have chord := head_adj ((orientation_run_respects_marks mag run).heads _ _ towardY)
  have towardLeft : marks.heads y left := by
    apply Classical.byContradiction
    intro absent
    have noArrow : ¬ marks.arrows left y := fun fixed =>
      recorded_arrow_then_circle_has_no_reverse_head sat fixed (flip_adj arrow.1) circles.1 old.2
    have xy : x ≠ y := by
      intro same
      subst y
      rcases arrow.1 with direct | reverse | pair
      · exact mag.acyclic _ _ direct (.refl _)
      · exact mag.acyclic _ _ reverse (.refl _)
      · exact (mag.ancestral _ _ pair).1 (.refl _)
    exact both.1 (balance x left y xy
      old.2 chord ⟨absent,noArrow⟩)
  exact .inl ⟨chord,towardY,towardLeft⟩

private theorem collider_can_use_recorded_ancestry (mag : BaseMAG base)
    (run : OrientationRun base marks) (sat : Saturated base marks) (balance : RecordedHeadBalance base marks)
    (acyclic : Acyclic (completeRecorded base marks circle))
    (ancestral : ∀ x y, Spouses (completeRecorded base marks circle) x y →
      ¬ Ancestor (completeRecorded base marks circle).directed x y ∧
      ¬ Ancestor (completeRecorded base marks circle).directed y x)
    (sameSkeleton : ∀ x y, GraphAdj base x y ↔ GraphAdj (completeRecorded base marks circle) x y)
    {condition : V → Prop} {left x right : V}
    (leftSpouse : Spouses (completeRecorded base marks circle) left x)
    (rightSpouse : Spouses (completeRecorded base marks circle) x right)
    (ancestor : AncestorOfCondition (completeRecorded base marks circle) condition x) :
    ∃ moved, Spouses (completeRecorded base marks circle) left moved ∧
      Spouses (completeRecorded base marks circle) moved right ∧
        AncestorOfCondition (recordedHeadAugment base marks) condition moved := by
  obtain ⟨after, last, shortest⟩ := shortest_directed_route_exists condition ancestor
  clear ancestor
  have route := shortest.route
  induction route with
  | here x => exact ⟨x,leftSpouse,rightSpouse,x,shortest.target,.refl x⟩
  | @step x y rest t first remaining ih =>
    rcases first.2 with fixed | circleArrow
    · exact ⟨x,leftSpouse,rightSpouse,t,shortest.target,
        (fixed_route_after_fixed_head mag run balance acyclic ancestral sameSkeleton
          shortest first fixed.1 remaining).ancestor⟩
    · exact ih (move_spouse_across_arrow mag run sat balance ancestral leftSpouse first circleArrow.1)
        (spouse_symm (move_spouse_across_arrow mag run sat balance ancestral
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

private theorem saturated_spouse_walk (mag : BaseMAG base) (run : OrientationRun base marks) (sat : Saturated base marks)
    (balance : RecordedHeadBalance base marks)
    (acyclic : Acyclic (completeRecorded base marks circle))
    (ancestral : ∀ x y, Spouses (completeRecorded base marks circle) x y →
      ¬ Ancestor (completeRecorded base marks circle).directed x y ∧
      ¬ Ancestor (completeRecorded base marks circle).directed y x)
    (sameSkeleton : ∀ x y, GraphAdj base x y ↔ GraphAdj (completeRecorded base marks circle) x y)
    {s t : V} (walk : SpouseWalk (completeRecorded base marks circle) (EndpointAncestor (completeRecorded base marks circle) s t) s t) :
    SpouseWalk (recordedHeadAugment base marks) (EndpointAncestor (recordedHeadAugment base marks) s t) s t := by
  have move {left middle right : V} (incoming : Spouses (completeRecorded base marks circle) left middle)
      (outgoing : Spouses (completeRecorded base marks circle) middle right)
      (reaches : EndpointAncestor (completeRecorded base marks circle) s t middle) :
      ∃ y, Spouses (completeRecorded base marks circle) left y ∧ Spouses (completeRecorded base marks circle) y right ∧
        EndpointAncestor (recordedHeadAugment base marks) s t y := by
    obtain ⟨y, first, last, new⟩ := collider_can_use_recorded_ancestry mag run sat balance acyclic ancestral
      sameSkeleton incoming outgoing (ancestor_condition_of_endpoint reaches)
    exact ⟨y, first, last, endpoint_of_ancestor_condition new⟩
  have fromInterior {x last : V} (remainder : SpouseWalk (completeRecorded base marks circle)
      (EndpointAncestor (completeRecorded base marks circle) s t) x last) :
      ∀ left, Spouses (completeRecorded base marks circle) left x → EndpointAncestor (completeRecorded base marks circle) s t x →
        SpouseWalk (recordedHeadAugment base marks) (EndpointAncestor (recordedHeadAugment base marks) s t) left last := by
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
theorem recorded_completion_inducing_reduces_to_head_augmentation (mag : BaseMAG base)
    (run : OrientationRun base marks) (sat : Saturated base marks) (balance : RecordedHeadBalance base marks)
    (acyclic : Acyclic (completeRecorded base marks circle))
    (ancestral : ∀ x y, Spouses (completeRecorded base marks circle) x y →
      ¬ Ancestor (completeRecorded base marks circle).directed x y ∧
      ¬ Ancestor (completeRecorded base marks circle).directed y x)
    (sameSkeleton : ∀ x y, GraphAdj base x y ↔ GraphAdj (completeRecorded base marks circle) x y)
    {s t : V} (nonadjacent : ¬ GraphAdj base s t)
    (inducing : projectedAdj (completeRecorded base marks circle) s t) : projectedAdj (recordedHeadAugment base marks) s t := by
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
    ∀ x, EndpointAncestor (completeRecorded base marks circle) s t x → EndpointAncestor (completeRecorded base marks circle) t s x)
  have ends := inducing_walk_has_head_at_source acyclic ancestral reversed
    (fun empty => nonempty (List.reverse_eq_nil_iff.mp empty))
  have allSpouses := spouse_walk_of_collider_walk walk begins ends
  obtain ⟨_, saturated⟩ := collider_walk_of_spouse_walk
    (saturated_spouse_walk mag run sat balance acyclic ancestral sameSkeleton allSpouses)
  obtain ⟨_, _, _, simplified, _, _⟩ := simplify_collider_walk saturated distinct
  exact ⟨_, _, _, simplified⟩

#print axioms recorded_completion_inducing_reduces_to_head_augmentation

end CtfLean.RecordedCompletionPaths
