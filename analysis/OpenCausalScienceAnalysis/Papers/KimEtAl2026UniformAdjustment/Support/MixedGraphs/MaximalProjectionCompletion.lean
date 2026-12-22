import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.MixedGraphs.BowDownward

/-!
# Completing a causal diagram by its maximal projection

Formally verifies the inducing-path argument for PAG
`lem:general-maximal-directed-part`. The maximal no-selection projection
uses the collider-path adjacency and ancestry-based marks from BowDownward.
-/

namespace CtfLean.MaximalProjectionCompletion

open BowDownward

variable {V : Type} {g : Diagram V}

def Acyclic (g : Diagram V) : Prop :=
  ∀ ⦃x y⦄, g.directed x y → ¬ Ancestor g.directed y x

theorem ancestor_trans {edges : Rel V} {x y z : V}
    (first : Ancestor edges x y) (last : Ancestor edges y z) : Ancestor edges x z := by
  induction last with
  | refl => exact first
  | tail _ edge ih => exact .tail ih edge

private theorem ancestor_prepend {edges : Rel V} {x y z : V}
    (edge : edges x y) (rest : Ancestor edges y z) : Ancestor edges x z :=
  ancestor_trans (.tail (.refl x) edge) rest

private theorem no_mutual_ancestry (acyclic : Acyclic g) {x y : V}
    (forward : Ancestor g.directed x y) (backward : Ancestor g.directed y x) : x = y := by
  cases forward with
  | refl => rfl
  | tail prior edge => exact (acyclic edge (ancestor_trans backward prior)).elim

private theorem marked_flip {x y : V} {a b : Bool} (edge : markedEdge g x a y b) :
    markedEdge g y b x a := by
  rcases edge with ⟨rfl, rfl, forward⟩ | ⟨rfl, rfl, backward⟩ | ⟨rfl, rfl, spouse⟩
  · exact .inr (.inl ⟨rfl, rfl, forward⟩)
  · exact .inl ⟨rfl, rfl, backward⟩
  · exact .inr (.inr ⟨rfl, rfl, spouse.elim Or.inr Or.inl⟩)

private theorem head_tail_direction {x y : V} {head : Bool}
    (edge : markedEdge g x false y head) : g.directed x y := by
  rcases edge with ⟨_, _, direct⟩ | ⟨impossible, _, _⟩ | ⟨impossible, _, _⟩
  · exact direct
  · cases impossible
  · cases impossible

/-- A walk has arrowheads on both incident edges at each interior vertex.
Its interior vertices can repeat. -/
inductive ColliderWalk (g : Diagram V) (ok : V → Prop) :
    V → Bool → V → Bool → List V → Prop
  | single : markedEdge g x a y b → ColliderWalk g ok x a y b []
  | prepend : markedEdge g x a y true → ok y → ColliderWalk g ok y true z b internal →
      ColliderWalk g ok x a z b (y :: internal)

theorem ColliderWalk.join {ok : V → Prop} {x y z : V} {a incoming b : Bool}
    {first last : List V} (firstWalk : ColliderWalk g ok x a y incoming first)
    (head : incoming = true) (atJunction : ok y)
    (suffix : ColliderWalk g ok y true z b last) :
    ColliderWalk g ok x a z b (first ++ y :: last) := by
  induction firstWalk with
  | single edge => exact .prepend (head ▸ edge) atJunction suffix
  | prepend edge okHere _ ih => exact .prepend edge okHere (ih head atJunction suffix)

theorem ColliderWalk.reverse {ok : V → Prop} {x y : V} {a b : Bool} {internal : List V}
    (walk : ColliderWalk g ok x a y b internal) :
    ColliderWalk g ok y b x a internal.reverse := by
  induction walk with
  | single edge => exact .single (marked_flip edge)
  | prepend edge okHere _ ih =>
    simpa only [List.reverse_cons] using ih.join rfl okHere (.single (marked_flip edge))

private theorem walk_of_path {ok other : V → Prop} {x y : V} {a b : Bool} {internal : List V}
    (path : ColliderPath g ok x a y b internal) (okImplies : ∀ v, ok v → other v) :
    ColliderWalk g other x a y b internal := by
  induction path with
  | single _ edge => exact .single edge
  | prepend _ _ _ edge admissible _ ih => exact .prepend edge (okImplies _ admissible) ih

private theorem path_from_internal {ok : V → Prop} {x y v : V} {a b : Bool}
    {internal : List V} (path : ColliderPath g ok x a y b internal) (mem : v ∈ internal) :
    ∃ rest, ColliderPath g ok v true y b rest := by
  induction path with
  | single _ _ => exact (List.not_mem_nil mem).elim
  | prepend _ _ _ _ _ suffix ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_, suffix⟩
    · exact ih later

/-- Removing repeated vertices preserves all requested endpoint arrowheads.
When an endpoint reappears internally its surviving mark is an arrowhead. -/
theorem simplify_collider_walk {ok : V → Prop} {x y : V} {a b : Bool} {internal : List V}
    (walk : ColliderWalk g ok x a y b internal) (different : x ≠ y) :
    ∃ a' b' rest, ColliderPath g ok x a' y b' rest ∧
      (a = true → a' = true) ∧ (b = true → b' = true) := by
  induction walk with
  | single edge =>
    exact ⟨_, _, [], .single different edge, fun h => h, fun h => h⟩
  | @prepend x a next stop b internal edge atNext rest ih =>
    classical
    by_cases finish : next = stop
    · subst next
      exact ⟨a, true, [], .single different edge, fun h => h, fun _ => rfl⟩
    · obtain ⟨firstMark, lastMark, remaining, path, keepsFirst, keepsLast⟩ := ih finish
      have head : firstMark = true := keepsFirst rfl
      subst firstMark
      by_cases start : x = next
      · subst x
        exact ⟨true, lastMark, remaining, path, fun _ => rfl, keepsLast⟩
      · by_cases seen : x ∈ remaining
        · obtain ⟨tail, trimmed⟩ := path_from_internal path seen
          exact ⟨true, lastMark, tail, trimmed, fun _ => rfl, keepsLast⟩
        · exact ⟨a, lastMark, next :: remaining,
            .prepend start different seen edge atNext path, fun h => h, keepsLast⟩

private theorem path_distinct {ok : V → Prop} {x y : V} {a b : Bool} {internal : List V}
    (path : ColliderPath g ok x a y b internal) : x ≠ y := by
  cases path with
  | single distinct _ => exact distinct
  | prepend _ distinct _ _ _ _ => exact distinct

private theorem left_tail_forces_ancestry (acyclic : Acyclic g)
    {x y : V} {a b : Bool} {internal : List V}
    (path : ColliderPath g (fun v => Ancestor g.directed v x ∨ Ancestor g.directed v y)
      x a y b internal) (tail : a = false) : Ancestor g.directed x y := by
  subst a
  cases path with
  | single _ edge => exact .tail (.refl x) (head_tail_direction edge)
  | prepend _ _ _ edge atNext _ =>
    have direct := head_tail_direction edge
    exact atNext.elim (fun back => (acyclic direct back).elim)
      (ancestor_prepend direct)

private theorem right_tail_aux (acyclic : Acyclic g) (source target : V)
    {x y : V} {a b : Bool} {internal : List V}
    (path : ColliderPath g (fun v => Ancestor g.directed v source ∨ Ancestor g.directed v target)
      x a y b internal)
    (atStart : x = source ∨ Ancestor g.directed x source ∨ Ancestor g.directed x target)
    (atEnd : y = target) (tail : b = false) : Ancestor g.directed target source := by
  induction path with
  | @single x' y' a' b' _ edge =>
    subst y'
    subst b'
    have direct := head_tail_direction (marked_flip edge)
    rcases atStart with rfl | reachesSource | reachesTarget
    · exact .tail (.refl target) direct
    · exact ancestor_prepend direct reachesSource
    · exact (acyclic direct reachesTarget).elim
  | prepend _ _ _ _ meets _ ih => exact ih (Or.inr meets) atEnd tail

private theorem right_tail_forces_ancestry (acyclic : Acyclic g)
    {x y : V} {a b : Bool} {internal : List V}
    (path : ColliderPath g (fun v => Ancestor g.directed v x ∨ Ancestor g.directed v y)
      x a y b internal) (tail : b = false) : Ancestor g.directed y x :=
  right_tail_aux acyclic x y path (Or.inl rfl) rfl tail

def completion (g : Diagram V) : Diagram V where
  directed x y := g.directed x y ∨ projectedDirected g x y
  bidirected x y := g.bidirected x y ∨ projectedBidirected g x y

theorem completion_ancestry_iff (g : Diagram V) (x y : V) :
    Ancestor (completion g).directed x y ↔ Ancestor g.directed x y := by
  constructor
  · intro path
    induction path with
    | refl => exact .refl _
    | tail _ edge ih =>
      exact edge.elim (Ancestor.tail ih) (fun reaches => ancestor_trans ih reaches.2)
  · intro path
    induction path with
    | refl => exact .refl _
    | tail _ edge ih => exact .tail ih (Or.inl edge)

private def AncestorOfPair (g : Diagram V) (s t x : V) : Prop :=
  Ancestor g.directed x s ∨ Ancestor g.directed x t

private theorem ancestor_of_pair_trans {s t x y : V} (first : Ancestor g.directed x y)
    (last : AncestorOfPair g s t y) : AncestorOfPair g s t x :=
  last.imp (ancestor_trans first) (ancestor_trans first)

private def Replaces (g : Diagram V) (s t x : V) (a : Bool) (y : V) (b : Bool) : Prop :=
  ∃ a' b' internal, ColliderWalk g (AncestorOfPair g s t) x a' y b' internal ∧
    (a = true → a' = true) ∧ (b = true → b' = true)

private theorem Replaces.reverse {s t x y : V} {a b : Bool} (replacement : Replaces g s t x a y b) :
    Replaces g s t y b x a := by
  obtain ⟨first, last, internal, walk, keepsFirst, keepsLast⟩ := replacement
  exact ⟨last, first, internal.reverse, walk.reverse, keepsLast, keepsFirst⟩

private theorem unchanged_edge_replaces {s t x y : V} {a b : Bool} (edge : markedEdge g x a y b) :
    Replaces g s t x a y b :=
  ⟨a, b, [], .single edge, fun h => h, fun h => h⟩

private theorem adjacency_replaces (acyclic : Acyclic g) {s t x y : V} {a b : Bool}
    (localAdj : projectedAdj g x y) (xGlobal : AncestorOfPair g s t x)
    (yGlobal : AncestorOfPair g s t y)
    (needsFirst : a = true → ¬ Ancestor g.directed x y)
    (needsLast : b = true → ¬ Ancestor g.directed y x) :
    Replaces g s t x a y b := by
  obtain ⟨first, last, internal, path⟩ := localAdj
  refine ⟨first, last, internal, walk_of_path path ?_, ?_, ?_⟩
  · intro internalVertex reaches
    exact reaches.elim (fun hx => ancestor_of_pair_trans hx xGlobal)
      (fun hy => ancestor_of_pair_trans hy yGlobal)
  · intro firstWanted
    cases h : first
    · exact (needsFirst firstWanted (left_tail_forces_ancestry acyclic path h)).elim
    · rfl
  · intro lastWanted
    cases h : last
    · exact (needsLast lastWanted (right_tail_forces_ancestry acyclic path h)).elim
    · rfl

private theorem completed_edge_replaces (acyclic : Acyclic g) {s t x y : V} {a b : Bool}
    (distinct : x ≠ y) (edge : markedEdge (completion g) x a y b)
    (xGlobal : AncestorOfPair g s t x) (yGlobal : AncestorOfPair g s t y) :
    Replaces g s t x a y b := by
  rcases edge with ⟨rfl, rfl, forward⟩ | ⟨rfl, rfl, backward⟩ | ⟨rfl, rfl, spouse⟩
  · rcases forward with original | ⟨inducing, ancestor⟩
    · exact unchanged_edge_replaces (.inl ⟨rfl, rfl, original⟩)
    · exact adjacency_replaces acyclic inducing xGlobal yGlobal
        (fun impossible => by cases impossible)
        (fun _ back => distinct (no_mutual_ancestry acyclic ancestor back))
  · rcases backward with original | ⟨inducing, ancestor⟩
    · exact unchanged_edge_replaces (.inr (.inl ⟨rfl, rfl, original⟩))
    · exact (adjacency_replaces (a := false) (b := true) acyclic inducing yGlobal xGlobal
        (fun impossible => by cases impossible)
        (fun _ back => distinct (no_mutual_ancestry acyclic back ancestor))).reverse
  · rcases spouse with (original | ⟨inducing, notFirst, notLast⟩) |
      (original | ⟨inducing, notFirst, notLast⟩)
    · exact unchanged_edge_replaces (.inr (.inr ⟨rfl, rfl, Or.inl original⟩))
    · exact adjacency_replaces acyclic inducing xGlobal yGlobal (fun _ => notFirst) (fun _ => notLast)
    · exact unchanged_edge_replaces (.inr (.inr ⟨rfl, rfl, Or.inr original⟩))
    · exact (adjacency_replaces (a := true) (b := true) acyclic inducing yGlobal xGlobal
        (fun _ => notFirst) (fun _ => notLast)).reverse

private theorem completed_path_replaces (acyclic : Acyclic g) {s t x y : V} {a b : Bool}
    {internal : List V} (path : ColliderPath (completion g) (AncestorOfPair g s t) x a y b internal)
    (xGlobal : AncestorOfPair g s t x) (yGlobal : AncestorOfPair g s t y) :
    Replaces g s t x a y b := by
  induction path with
  | single distinct edge => exact completed_edge_replaces acyclic distinct edge xGlobal yGlobal
  | prepend atFirst _ _ edge atNext _ ih =>
    obtain ⟨first, middle, firstInterior, walk, keepsFirst, keepsMiddle⟩ :=
      completed_edge_replaces acyclic atFirst edge xGlobal atNext
    obtain ⟨nextMark, last, suffix, nextWalk, keepsNext, keepsLast⟩ := ih atNext yGlobal
    have head : nextMark = true := keepsNext rfl
    subst nextMark
    exact ⟨first, last, _, walk.join (keepsMiddle rfl) atNext nextWalk, keepsFirst, keepsLast⟩

private theorem path_change_ancestry {graph : Diagram V} {old new : V → Prop} {x y : V}
    {a b : Bool} {internal : List V} (path : ColliderPath graph old x a y b internal)
    (preserves : ∀ v, old v → new v) : ColliderPath graph new x a y b internal := by
  induction path with
  | single distinct edge => exact .single distinct edge
  | prepend first last fresh edge ok _ ih => exact .prepend first last fresh edge (preserves _ ok) ih

/-- Completion adds no inducing adjacency. -/
theorem completion_projectedAdj_iff (g : Diagram V) (acyclic : Acyclic g) (s t : V) :
    projectedAdj (completion g) s t ↔ projectedAdj g s t := by
  constructor
  · rintro ⟨a, b, internal, path⟩
    have global : ColliderPath (completion g) (AncestorOfPair g s t) s a t b internal :=
      path_change_ancestry path (fun v h => h.imp (completion_ancestry_iff g v s).mp
        (completion_ancestry_iff g v t).mp)
    obtain ⟨_, _, _, walk, _, _⟩ :=
      completed_path_replaces acyclic global (Or.inl (.refl s)) (Or.inr (.refl t))
    obtain ⟨first, last, tail, simple, _, _⟩ := simplify_collider_walk walk (path_distinct path)
    exact ⟨first, last, tail, simple⟩
  · rintro ⟨a, b, internal, path⟩
    have lifts := path.mono (h := completion g) (fun _ _ h => Or.inl h) (fun _ _ h => Or.inl h)
    exact ⟨a, b, internal, path_change_ancestry lifts (fun v h =>
      h.imp (completion_ancestry_iff g v s).mpr (completion_ancestry_iff g v t).mpr)⟩

/-- Adding the projected MAG's edges preserves the entire maximal projection. -/
theorem completion_preserves_projection (g : Diagram V) (acyclic : Acyclic g) :
    (∀ s t, projectedDirected (completion g) s t ↔ projectedDirected g s t) ∧
    (∀ s t, projectedBidirected (completion g) s t ↔ projectedBidirected g s t) :=
  ⟨fun s t => and_congr (completion_projectedAdj_iff g acyclic s t)
      (completion_ancestry_iff g s t),
    fun s t => and_congr (completion_projectedAdj_iff g acyclic s t)
      (and_congr (not_congr (completion_ancestry_iff g s t))
        (not_congr (completion_ancestry_iff g t s)))⟩

theorem completion_acyclic (g : Diagram V) (acyclic : Acyclic g) : Acyclic (completion g) := by
  intro s t edge back
  have originalBack := (completion_ancestry_iff g t s).mp back
  rcases edge with prior | ⟨⟨_, _, _, path⟩, ancestor⟩
  · exact acyclic prior originalBack
  · exact path_distinct path (no_mutual_ancestry acyclic ancestor originalBack)

/-- An edge-maximal representative with fixed projection has exactly the
directed edges of that projection. Maximality is expressed through its
consequence for the acyclic completion, which has the same projection. -/
theorem maximal_representative_directed_iff (g : Diagram V) (acyclic : Acyclic g)
    (maximal : ∀ h : Diagram V, Acyclic h →
      Subrel g.directed h.directed → Subrel g.bidirected h.bidirected →
      (∀ s t, projectedDirected h s t ↔ projectedDirected g s t) →
      (∀ s t, projectedBidirected h s t ↔ projectedBidirected g s t) →
      Subrel h.directed g.directed)
    (s t : V) : g.directed s t ↔ projectedDirected g s t := by
  constructor
  · intro edge
    have distinct : s ≠ t := by
      intro equal
      subst t
      exact acyclic edge (.refl s)
    exact ⟨⟨false, true, [], .single distinct (.inl ⟨rfl, rfl, edge⟩)⟩, .tail (.refl s) edge⟩
  · intro projected
    obtain ⟨directed, bidirected⟩ := completion_preserves_projection g acyclic
    apply maximal (completion g) (completion_acyclic g acyclic)
      (fun _ _ edge => Or.inl edge) (fun _ _ edge => Or.inl edge) directed bidirected
    exact Or.inr projected

#print axioms simplify_collider_walk
#print axioms completion_preserves_projection
#print axioms completion_acyclic
#print axioms maximal_representative_directed_iff

end CtfLean.MaximalProjectionCompletion
