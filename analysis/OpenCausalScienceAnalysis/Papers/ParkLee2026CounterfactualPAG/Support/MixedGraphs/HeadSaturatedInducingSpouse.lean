import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.HeadSaturatedRouteRank

/-! A nontrivial inducing path in an ancestral graph has only spouse
edges, with incomparable endpoints. -/

namespace CtfLean.HeadSaturatedInducingSpouse

open BowDownward LatentProjection MSeparation MaximalProjectionCompletion
open LoyalHeadSaturatedPaths HeadSaturatedSpouseScan HeadSaturatedRouteRank

variable {V : Type} {base : Diagram V}

def EndpointAncestor (graph : Diagram V) (s t x : V) : Prop :=
  Ancestor graph.directed x s ∨ Ancestor graph.directed x t

structure InducingSpouseRoute (base : Diagram V) (s t : V) (after : List V) : Prop where
  route : InvariantSpouseRoute base s after t
  simple : (s :: after).Nodup
  ancestry : ∀ x ∈ s :: after, EndpointAncestor (headSaturated base) s t x

private theorem arrival_head_blocks {g : Diagram V} (acyclic : Acyclic g)
    (ancestral : ∀ x y, Spouses g x y → ¬ Ancestor g.directed x y ∧ ¬ Ancestor g.directed y x)
    {x y : V} {mark : Bool} (edge : markedEdge g x mark y true) : ¬ Ancestor g.directed y x := by
  rcases edge with ⟨_, _, dir⟩ | ⟨_, impossible, _⟩ | ⟨_, _, pair⟩
  · exact acyclic dir
  · cases impossible
  · exact (ancestral _ _ pair).2

private theorem last_collider_blocks_endpoint_ancestry {g : Diagram V} (acyclic : Acyclic g)
    (ancestral : ∀ x y, Spouses g x y → ¬ Ancestor g.directed x y ∧ ¬ Ancestor g.directed y x)
    {s t x y : V} {a b : Bool} {inside : List V}
    (walk : ColliderWalk g (EndpointAncestor g s t) x a y b inside)
    (starts : EndpointAncestor g s t x) (headStart : a = true) (finish : y = t)
    (reaches : Ancestor g.directed s t) : False := by
  induction walk with
  | single marks =>
    cases headStart
    cases finish
    have goesToT := starts.elim (fun reachesS => ancestor_trans reachesS reaches) id
    exact arrival_head_blocks acyclic ancestral (ScoredActiveSplices.flip_marked_edge marks) goesToT
  | prepend _ parent _ ih => exact ih parent rfl finish

private theorem inducing_walk_head_at_start {g : Diagram V} (acyclic : Acyclic g)
    (ancestral : ∀ x y, Spouses g x y → ¬ Ancestor g.directed x y ∧ ¬ Ancestor g.directed y x)
    {s t : V} {a b : Bool} {inside : List V}
    (walk : ColliderWalk g (EndpointAncestor g s t) s a t b inside)
    (longer : inside ≠ []) : a = true := by
  cases a with
  | true => rfl
  | false =>
    cases walk with
    | single => contradiction
    | @prepend s _ mid t b rest marks parent following =>
      have arrow : g.directed s mid := by
        rcases marks with ⟨_, _, edge⟩ | ⟨impossible, _, _⟩ | ⟨impossible, _, _⟩
        · exact edge
        · cases impossible
        · cases impossible
      have toT := parent.resolve_left (acyclic arrow)
      exact (last_collider_blocks_endpoint_ancestry acyclic ancestral following parent rfl rfl
        (ancestor_trans (.tail (.refl _) arrow) toT)).elim

private theorem collider_walk_map {g : Diagram V} {ok more : V → Prop}
    {x y : V} {a b : Bool} {inside : List V} (walk : ColliderWalk g ok x a y b inside)
    (implies : ∀ v, ok v → more v) : ColliderWalk g more x a y b inside := by
  induction walk with
  | single marks => exact .single marks
  | prepend marks here _ ih => exact .prepend marks (implies _ here) ih

private theorem path_to_walk_and_nodup {g : Diagram V} {ok : V → Prop}
    {s t : V} {a b : Bool} {inside : List V} (path : ColliderPath g ok s a t b inside) :
    ColliderWalk g ok s a t b inside ∧ (s :: (inside ++ [t])).Nodup := by
  induction path with
  | single distinct marks => exact ⟨.single marks, by simp [distinct]⟩
  | prepend nextDistinct endDistinct fresh marks admissible _ ih =>
    refine ⟨.prepend marks admissible ih.1, List.nodup_cons.mpr ⟨?_, ih.2⟩⟩
    simpa only [List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, not_false_eq_true, and_true, not_or] using
      And.intro nextDistinct (And.intro fresh endDistinct)

private theorem spouse_of_both_heads {g : Diagram V} {x y : V} (marks : markedEdge g x true y true) : Spouses g x y := by
  rcases marks with ⟨no, _, _⟩ | ⟨_, no, _⟩ | ⟨_, _, both⟩
  · cases no
  · cases no
  · exact both

private theorem route_of_walk {ok : V → Prop} {s t : V} {a b : Bool} {inside : List V}
    (walk : ColliderWalk (headSaturated base) ok s a t b inside) (starts : a = true) (ends : b = true) :
    InvariantSpouseRoute base s (inside ++ [t]) t ∧ ∀ x ∈ inside, ok x := by
  induction walk with
  | single marks =>
    cases starts
    cases ends
    exact ⟨.step (spouse_of_both_heads marks) (.here _), by simp⟩
  | prepend marks center _ ih =>
    have rest := ih rfl ends
    refine ⟨.step (spouse_of_both_heads (starts ▸ marks)) rest.1, ?_⟩
    intro x member
    rcases List.mem_cons.mp member with rfl | later
    · exact center
    · exact rest.2 x later

theorem nonadjacent_inducing_path_has_spouse_route (acyclic : Acyclic (headSaturated base))
    (ancestral : ∀ x y, Spouses (headSaturated base) x y →
      ¬ Ancestor (headSaturated base).directed x y ∧ ¬ Ancestor (headSaturated base).directed y x)
    {s t : V} (absent : ¬ GraphAdj (headSaturated base) s t)
    (adj : projectedAdj (headSaturated base) s t) :
    ∃ after, InducingSpouseRoute base s t after := by
  obtain ⟨a, b, inside, path⟩ := adj
  have ⟨walk, simple⟩ := path_to_walk_and_nodup path
  have longer : inside ≠ [] := by
    intro short
    subst inside
    apply absent
    cases path with
    | single _ marks =>
      rcases marks with ⟨_, _, edge⟩ | ⟨_, _, back⟩ | ⟨_, _, pair⟩
      · exact .inl edge
      · exact .inr (.inl back)
      · exact .inr (.inr pair)
  have starts := inducing_walk_head_at_start acyclic ancestral walk longer
  have reverse := collider_walk_map walk.reverse (fun _ ok => ok.elim Or.inr Or.inl :
    ∀ x, EndpointAncestor (headSaturated base) s t x → EndpointAncestor (headSaturated base) t s x)
  have ends := inducing_walk_head_at_start acyclic ancestral reverse
    (fun empty => longer (List.reverse_eq_nil_iff.mp empty))
  obtain ⟨route, valid⟩ := route_of_walk walk starts ends
  refine ⟨inside ++ [t], route, simple, ?_⟩
  intro x appears
  rcases List.mem_cons.mp appears with rfl | later
  · exact .inl (.refl _)
  · rcases List.mem_append.mp later with interior | last
    · exact valid x interior
    · cases List.mem_singleton.mp last
      exact .inr (.refl t)

private theorem last_spouse {s t : V} {after : List V} (route : InvariantSpouseRoute base s after t)
    (separate : s ≠ t) : ∃ before ∈ s :: after, Spouses (headSaturated base) before t := by
  induction route with
  | here => exact (separate rfl).elim
  | @step x y rest t first following ih =>
    by_cases equal : y = t
    · subst y
      exact ⟨x, List.mem_cons_self, first⟩
    · obtain ⟨before, found, paired⟩ := ih equal
      exact ⟨before, List.mem_cons_of_mem _ found, paired⟩

theorem inducing_endpoints_incomparable {s t : V} {after : List V}
    (path : InducingSpouseRoute base s t after) (separate : s ≠ t)
    (ancestral : ∀ x y, Spouses (headSaturated base) x y →
      ¬ Ancestor (headSaturated base).directed x y ∧ ¬ Ancestor (headSaturated base).directed y x) :
    ¬ Ancestor (headSaturated base).directed s t ∧ ¬ Ancestor (headSaturated base).directed t s := by
  constructor
  · intro reaches
    obtain ⟨x, seen, pair⟩ := last_spouse path.route separate
    have leads := (path.ancestry x seen).elim (fun towardS => ancestor_trans towardS reaches) id
    exact (ancestral x t pair).1 leads
  · intro reaches
    cases step : path.route with
    | here => exact separate rfl
    | @step x y rest t pair _ =>
      have first := path.ancestry y (List.mem_cons_of_mem _ List.mem_cons_self)
      have leads := first.elim id (fun towardT => ancestor_trans towardT reaches)
      exact (ancestral _ y pair).2 leads

#print axioms nonadjacent_inducing_path_has_spouse_route
#print axioms inducing_endpoints_incomparable

end CtfLean.HeadSaturatedInducingSpouse
