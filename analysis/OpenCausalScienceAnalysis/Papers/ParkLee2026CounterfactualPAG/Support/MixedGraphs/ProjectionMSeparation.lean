import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ProjectionMConnection
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.MixedGraphs.MActiveWalks
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.MixedGraphs.OrdinaryProjectionSeparation

/-!
# Recovering an original active path from its maximal projection

Expand each edge of a projected active path to an original inducing path.
Its introduced collider turns may be inactive, but each such turn is
ancestral to an original endpoint. A directed route to that endpoint
contains no conditioned vertex, and replaces the corresponding side of
the walk. The number of inactive turns decreases strictly.
-/

namespace CtfLean.ProjectionMSeparation

open BowDownward LatentProjection MaximalProjectionCompletion MAGMarkExtension
  MSeparation MActiveWalks ProjectionMConnection

variable {V : Type} {g n : Diagram V} {condition : V → Prop}

def ReachableContext (g : Diagram V) (condition : V → Prop) (s t v : V) : Prop :=
  AncestorOfCondition g condition v ∨ EndpointAncestor g s t v

def LooseAt (g : Diagram V) (condition : V → Prop) (s t v : V) (i o : Bool) : Prop :=
  (i = true ∧ o = true → ReachableContext g condition s t v) ∧
  (¬ (i = true ∧ o = true) → ¬ condition v)

private theorem context_prepend {s t before after : V}
    (first : Ancestor g.directed before after)
    (context : ReachableContext g condition s t after) :
    ReachableContext g condition s t before := by
  rcases context with ⟨inCond, membership, ancestor⟩ | endpoint
  · exact Or.inl ⟨inCond, membership, ancestor_trans first ancestor⟩
  · exact Or.inr (endpoint.imp (ancestor_trans first) (ancestor_trans first))

private theorem no_cond_of_no_ancestor {x y : V} (avoid : ¬ AncestorOfCondition g condition x)
    (reaches : Ancestor g.directed x y) : ¬ condition y :=
  fun conditioned => avoid ⟨y, conditioned, reaches⟩

private theorem no_conditioned_directed_walk {x y : V} (notOpened : ¬ AncestorOfCondition g condition x)
    (distinct : x ≠ y) (reaches : Ancestor g.directed x y) :
    ∃ inside, MixedWalk g (ActiveAt g condition) x false y true inside := by
  induction reaches with
  | refl => exact (distinct rfl).elim
  | @tail mid finish prior last ih =>
    by_cases isStart : x = mid
    · subst mid
      exact ⟨[], .edge (.inl ⟨rfl, rfl, last⟩)⟩
    · obtain ⟨before, walking⟩ := ih isStart
      have nonconditioned : ¬ condition mid := no_cond_of_no_ancestor notOpened prior
      have turn : ActiveAt g condition mid true false := by
        constructor
        · intro both
          cases both.2
        · intro _
          exact nonconditioned
      exact ⟨_, walking.join turn (.edge (.inl ⟨rfl, rfl, last⟩))⟩

/-- A loose walk records how many of its collider turns remain inactive. -/
inductive PendingWalk (g : Diagram V) (condition : V → Prop) (s t : V) :
    V → Bool → V → Bool → List V → Nat → Prop
  | edge {x y : V} {a b : Bool} : markedEdge g x a y b → PendingWalk g condition s t x a y b [] 0
  | active {x y z : V} {a i o b : Bool} {inside : List V} {count : Nat} :
      markedEdge g x a y i → ActiveAt g condition y i o →
      PendingWalk g condition s t y o z b inside count →
      PendingWalk g condition s t x a z b (y :: inside) count
  | inactive {x y z : V} {a b : Bool} {inside : List V} {count : Nat} :
      markedEdge g x a y true → ¬ AncestorOfCondition g condition y → EndpointAncestor g s t y →
      PendingWalk g condition s t y true z b inside count →
      PendingWalk g condition s t x a z b (y :: inside) (count + 1)

private theorem pending_of_loose {s t x y : V} {a b : Bool} {inside : List V}
    (walk : MixedWalk g (LooseAt g condition s t) x a y b inside) :
    ∃ count, PendingWalk g condition s t x a y b inside count := by
  induction walk with
  | edge mark => exact ⟨0, .edge mark⟩
  | @prepend x mid y a i o b inside mark turn _ ih =>
    obtain ⟨count, later⟩ := ih
    classical
    by_cases collider : i = true ∧ o = true
    · obtain ⟨rfl, rfl⟩ := collider
      by_cases openIt : AncestorOfCondition g condition mid
      · exact ⟨count, .active mark ⟨fun _ => openIt, fun lack => (lack ⟨rfl, rfl⟩).elim⟩ later⟩
      · exact ⟨count + 1, .inactive mark openIt ((turn.1 ⟨rfl, rfl⟩).resolve_left openIt) later⟩
    · exact ⟨count, .active mark ⟨fun impossible => (collider impossible).elim, turn.2⟩ later⟩

private theorem pending_zero_is_active {s t x y : V} {a b : Bool} {inside : List V}
    {count : Nat} (walk : PendingWalk g condition s t x a y b inside count) (zero : count = 0) :
    MixedWalk g (ActiveAt g condition) x a y b inside := by
  induction walk with
  | edge mark => exact .edge mark
  | active mark turn _ ih => exact .prepend mark turn (ih zero)
  | inactive _ _ _ _ _ => omega

private theorem join_active_pending {s t x y z : V} {a i o b : Bool}
    {first last : List V} {count : Nat}
    (before : MixedWalk g (ActiveAt g condition) x a y i first)
    (turn : ActiveAt g condition y i o)
    (after : PendingWalk g condition s t y o z b last count) :
    PendingWalk g condition s t x a z b (first ++ y :: last) count := by
  induction before with
  | edge mark => exact .active mark turn after
  | prepend mark current _ ih => exact .active mark current (ih turn after)

/-- The first inactive turn has an active prefix and a strictly smaller
pending suffix. -/
private theorem first_inactive {s t x y : V} {a b : Bool}
    {inside : List V} {count : Nat}
    (walk : PendingWalk g condition s t x a y b inside count) (positive : 0 < count) :
    ∃ pivot first last restCount,
      MixedWalk g (ActiveAt g condition) x a pivot true first ∧
      ¬ AncestorOfCondition g condition pivot ∧ EndpointAncestor g s t pivot ∧
      PendingWalk g condition s t pivot true y b last restCount ∧ restCount < count := by
  induction walk with
  | edge mark => exact (Nat.lt_irrefl 0 positive).elim
  | active mark turn _ ih =>
    obtain ⟨pivot, first, last, restCount, earlier, blocked, endpoint, later, less⟩ := ih positive
    exact ⟨pivot, _, last, restCount, .prepend mark turn earlier, blocked, endpoint, later, less⟩
  | inactive mark blocked endpoint later _ =>
    exact ⟨_, [], _, _, .edge mark, blocked, endpoint, later, Nat.lt_succ_self _⟩

/-- A loose endpoint-ancestral walk suffices for m-connection. At the first
inactive collider, choose a directed arm to its ancestor endpoint. If the
arm leads to the target, the retained prefix was already active. If it
leads to the source, only the strictly smaller pending suffix remains. -/
theorem loose_walk_has_active_walk {s t : V} {a b : Bool} {inside : List V}
    (walk : MixedWalk g (LooseAt g condition s t) s a t b inside) : ActiveWalk g condition s t := by
  obtain ⟨count, witnessed⟩ := pending_of_loose walk
  suffices solve : ∀ count, ∀ {a b : Bool} {inside : List V},
      PendingWalk g condition s t s a t b inside count → ActiveWalk g condition s t from
    solve count witnessed
  intro count
  refine Nat.lt_wfRel.wf.induction (C := fun count => ∀ {a b : Bool} {inside : List V},
    PendingWalk g condition s t s a t b inside count → ActiveWalk g condition s t) count ?_
  intro count ih a b inside pending
  by_cases none : count = 0
  · exact ⟨a, b, inside, pending_zero_is_active pending none⟩
  have many : 0 < count := Nat.pos_of_ne_zero none
  obtain ⟨pivot, first, last, restCount, early, notOpened, endpoint, later, smaller⟩ :=
    first_inactive pending many
  have unconditioned : ¬ condition pivot := fun supplied => notOpened ⟨pivot, supplied, .refl pivot⟩
  rcases endpoint with reachesSource | reachesTarget
  · by_cases already : pivot = s
    · subst pivot
      exact ih restCount smaller later
    · obtain ⟨newFirst, directedArm⟩ := no_conditioned_directed_walk notOpened already reachesSource
      have splice : ActiveAt g condition pivot false true :=
        ⟨(fun both => Bool.noConfusion both.1), fun _ => unconditioned⟩
      exact ih restCount smaller (join_active_pending directedArm.reverse_active splice later)
  · by_cases already : pivot = t
    · subst pivot
      exact ⟨a, true, first, early⟩
    · obtain ⟨newLast, directedArm⟩ := no_conditioned_directed_walk notOpened already reachesTarget
      have splice : ActiveAt g condition pivot true false :=
        ⟨(fun both => Bool.noConfusion both.2), fun _ => unconditioned⟩
      exact ⟨a, true, _, early.join splice directedArm⟩

/-- The maximal-projection mark at an endpoint is an arrowhead only if
the old diagram has no directed path from that endpoint to the other. -/
private theorem marked_adjacency_heads (acyclic : Acyclic g) (projection : ProjectsTo g n)
    {x y : V} {a b : Bool} (edge : markedEdge n x a y b) :
    projectedAdj g x y ∧ (a = true → ¬ Ancestor g.directed x y) ∧
      (b = true → ¬ Ancestor g.directed y x) := by
  have distinctFromAdj : projectedAdj g x y → x ≠ y := by
    rintro ⟨_, _, _, path⟩
    cases path with
    | single distinct _ => exact distinct
    | prepend _ distinct _ _ _ _ => exact distinct
  have noMutual : x ≠ y → Ancestor g.directed x y → Ancestor g.directed y x → False := by
    intro distinct forward backward
    cases forward with
    | refl => exact distinct rfl
    | tail prior last => exact acyclic last (ancestor_trans backward prior)
  rcases edge with ⟨rfl, rfl, forward⟩ | ⟨rfl, rfl, backward⟩ | ⟨rfl, rfl, spouses⟩
  · have old := (projection.directed x y).mpr forward
    exact ⟨old.1, (fun forbidden => by cases forbidden),
      fun _ => noMutual (distinctFromAdj old.1) old.2⟩
  · have adjacent := (projection.adjacency x y).mpr (Or.inr (Or.inl backward))
    have old := (projection.directed y x).mpr backward
    exact ⟨adjacent, fun _ reached => noMutual (distinctFromAdj adjacent) reached old.2,
      fun forbidden => by cases forbidden⟩
  · have old := (projection.bidirected x y).mpr spouses
    exact ⟨old.1, fun _ => old.2.1, fun _ => old.2.2⟩

private theorem collider_path_walk {ok : V → Prop} {x y : V} {a b : Bool} {inside : List V}
    (path : ColliderPath g ok x a y b inside) : ColliderWalk g ok x a y b inside := by
  induction path with
  | single _ mark => exact .single mark
  | prepend _ _ _ mark allowed _ ih => exact .prepend mark allowed ih

private theorem collider_walk_map {ok next : V → Prop} {x y : V}
    {a b : Bool} {inside : List V} (path : ColliderWalk g ok x a y b inside)
    (modify : ∀ x, ok x → next x) : ColliderWalk g next x a y b inside := by
  induction path with
  | single mark => exact .single mark
  | prepend mark allowed _ ih => exact .prepend mark (modify _ allowed) ih

private theorem first_tail_in_collider_walk (acyclic : Acyclic g) {x y : V}
    {a b : Bool} {inside : List V}
    (walk : ColliderWalk g (EndpointAncestor g x y) x a y b inside)
    (tail : a = false) : Ancestor g.directed x y := by
  subst a
  have tailEdge {s t : V} {mark : Bool} (e : markedEdge g s false t mark) : g.directed s t := by
    rcases e with ⟨_, _, directed⟩ | ⟨impossible, _⟩ | ⟨impossible, _⟩
    · exact directed
    · cases impossible
    · cases impossible
  cases walk with
  | single mark => exact .tail (.refl _) (tailEdge mark)
  | prepend mark reaches _ =>
    exact reaches.elim (fun wrong => (acyclic (tailEdge mark) wrong).elim)
      (ancestor_trans (.tail (.refl _) (tailEdge mark)))

private theorem last_tail_in_collider_walk (acyclic : Acyclic g) {x y : V}
    {a b : Bool} {inside : List V}
    (walk : ColliderWalk g (EndpointAncestor g x y) x a y b inside)
    (tail : b = false) : Ancestor g.directed y x :=
  first_tail_in_collider_walk acyclic
    (collider_walk_map walk.reverse (fun _ h => h.elim Or.inr Or.inl)) tail

private theorem collider_walk_loosen {s t x y : V} {a b : Bool} {inside : List V}
    (walk : ColliderWalk g (ReachableContext g condition s t) x a y b inside) :
    MixedWalk g (LooseAt g condition s t) x a y b inside := by
  induction walk with
  | single mark => exact .edge mark
  | prepend mark context _ ih =>
    exact .prepend mark ⟨fun _ => context, fun wrong => (wrong ⟨rfl, rfl⟩).elim⟩ ih

private theorem lift_projected_edge (acyclic : Acyclic g) (projection : ProjectsTo g n)
    {s t x y : V} {a b : Bool} (mark : markedEdge n x a y b)
    (first : ReachableContext g condition s t x) (last : ReachableContext g condition s t y) :
    ∃ a' b' inside, MixedWalk g (LooseAt g condition s t) x a' y b' inside ∧
      (a = true → a' = true) ∧ (b = true → b' = true) := by
  obtain ⟨⟨a', b', inside, path⟩, headFirst, headLast⟩ :=
    marked_adjacency_heads acyclic projection mark
  have old := collider_path_walk path
  have within : ColliderWalk g (ReachableContext g condition s t) x a' y b' inside :=
    collider_walk_map old (fun _ h => h.elim (fun reaches => context_prepend reaches first)
      (fun reaches => context_prepend reaches last))
  refine ⟨a', b', inside, collider_walk_loosen within, ?_, ?_⟩
  · intro needed
    cases a' with
    | true => rfl
    | false => exact (headFirst needed (first_tail_in_collider_walk acyclic old rfl)).elim
  · intro needed
    cases b' with
    | true => rfl
    | false => exact (headLast needed (last_tail_in_collider_walk acyclic old rfl)).elim

private theorem projected_walk_lifts_loose (acyclic : Acyclic g) (projection : ProjectsTo g n)
    {s t x y : V} {a b : Bool} {inside : List V}
    (walk : MixedWalk n (ActiveAt n condition) x a y b inside)
    (first : ReachableContext g condition s t x) (last : ReachableContext g condition s t y)
    (interior : ∀ v ∈ inside, ReachableContext g condition s t v) :
    ∃ a' b' expanded, MixedWalk g (LooseAt g condition s t) x a' y b' expanded ∧
      (a = true → a' = true) ∧ (b = true → b' = true) := by
  induction walk with
  | edge mark => exact lift_projected_edge acyclic projection mark first last
  | @prepend x mid y a i o b inside mark turn tail ih =>
    have atMid := interior mid List.mem_cons_self
    obtain ⟨a', i', before, made, keepsA, keepsIncoming⟩ :=
      lift_projected_edge acyclic projection mark first atMid
    obtain ⟨o', b', after, later, keepsOutgoing, keepsB⟩ :=
      ih atMid last (fun v mem => interior v (List.mem_cons_of_mem _ mem))
    have junction : LooseAt g condition s t mid i' o' :=
      ⟨fun _ => atMid,
        fun notHeads => turn.2 (fun heads => notHeads ⟨keepsIncoming heads.1, keepsOutgoing heads.2⟩)⟩
    exact ⟨a', b', _, made.join junction later, keepsA, keepsB⟩

/-- Every m-active path after maximal projection has an m-active preimage
in the original acyclic diagram, for any conditioning set. -/
theorem mconnected_from_projection (acyclic : Acyclic g) (projection : ProjectsTo g n)
    {s t : V} (connected : MConnected n condition s t) : MConnected g condition s t := by
  obtain ⟨a, b, inside, projected, simple⟩ := connected
  have distinct : s ≠ t := fun e => (List.nodup_cons.mp simple).1
    (List.mem_append_right _ (List.mem_singleton.mpr e))
  have mapAnc := projection_ancestry_iff acyclic projection
  have inContext (v : V) (mem : v ∈ inside) : ReachableContext g condition s t v := by
    rcases active_interior_ancestry projected mem with ancestor | ⟨k, included, ancestor⟩
    · exact Or.inr (ancestor.imp (mapAnc v s).mpr (mapAnc v t).mpr)
    · exact Or.inl ⟨k, included, (mapAnc v k).mpr ancestor⟩
  obtain ⟨a', b', expanded, loose, _, _⟩ := projected_walk_lifts_loose acyclic projection projected
    (Or.inr (Or.inl (.refl s))) (Or.inr (Or.inr (.refl t))) inContext
  exact (active_walk_iff_mconnected g condition s t distinct).mp (loose_walk_has_active_walk loose)

/-- Maximal ancestral projection preserves all pairwise separation judgments. -/
theorem maximal_projection_mconnection_iff (acyclic : Acyclic g) (projection : ProjectsTo g n)
    (condition : V → Prop) (s t : V) :
    MConnected n condition s t ↔ MConnected g condition s t :=
  ⟨mconnected_from_projection acyclic projection, mconnected_of_projection acyclic projection⟩

theorem maximal_projection_markov_equivalent (acyclic : Acyclic g) (projection : ProjectsTo g n) :
    MarkovEquivalent g n :=
  fun s t condition _ _ _ => (maximal_projection_mconnection_iff acyclic projection condition s t).symm

section FullDAG

open WorldTerms HiddenElimination ObservedProjection HiddenColliderDetours
  LatentSegmentCompression OrdinaryProjectionSeparation

universe v r
variable {Full Root : Type} {Value : Full → Type v} {RootValue : Root → Type r}
variable {graph : Graph Full} {visible : Full → Prop}

/-- The specifically defined ordinary latent projection is acyclic by its
inherited topological order on the retained observed variables. -/
theorem ordinary_projection_acyclic (scm : RootSCM Value RootValue graph) :
    Acyclic (ordinaryProjection scm visible) := by
  intro x y edge backwards
  have rises := (observedGraph graph visible).parentBefore edge
  have returns := ancestor_rank_le (r := (ordinaryProjection scm visible).directed)
    (observedGraph graph visible).rank (fun step => (observedGraph graph visible).parentBefore step)
    backwards
  exact Nat.not_lt_of_ge returns rises

/-- An ordinary latent projection followed by its maximal projection
has exactly the observed m-connections of the arbitrary full DAG.
The candidate maximal projected graph is specified by its adjacency
and ancestry-based marks, rather than by a conditioning premise. -/
theorem full_DAG_maximal_projection_mconnection_iff
    (scm : RootSCM Value RootValue graph) {mag : Diagram (Observed visible)}
    (projection : ProjectsTo (ordinaryProjection scm visible) mag)
    (given : Observed visible → Prop) (s t : Observed visible) :
    MConnected mag given s t ↔ MConnected (dagDiagram (promotedGraph scm))
      (promotedCondition visible given) (.inl s.val) (.inl t.val) :=
  (maximal_projection_mconnection_iff (ordinary_projection_acyclic scm) projection given s t).trans
    (ordinary_mconnection_iff scm given s t)

end FullDAG

#print axioms loose_walk_has_active_walk
#print axioms mconnected_from_projection
#print axioms maximal_projection_markov_equivalent
#print axioms full_DAG_maximal_projection_mconnection_iff

end CtfLean.ProjectionMSeparation
