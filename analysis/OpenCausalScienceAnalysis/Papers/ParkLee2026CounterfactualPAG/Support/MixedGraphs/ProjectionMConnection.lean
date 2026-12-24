import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.MixedGraphs.MSeparation

/-!
# The forward separation implication for maximal projection

An active trace keeps an inducing walk in the old graph behind each current
edge. When a projected tail would block a conditioned old collider, the
two surrounding witnesses are joined through this collider and the trace
shortens. There is always an m-active projected path in the forward
direction. This is the direction used in PAG's one-mark transfer.
-/

namespace CtfLean.ProjectionMConnection

open BowDownward LatentProjection MaximalProjectionCompletion MAGMarkExtension MSeparation

variable {V : Type} {g n : Diagram V} {condition : V → Prop}

/-- The mark of a maximal projected edge is a tail exactly when the
endpoint is an ancestor of the other endpoint in the old graph. -/
noncomputable def markAt (g : Diagram V) (here other : V) : Bool :=
  open scoped Classical in
  if Ancestor g.directed here other then false else true

theorem markAt_tail_iff (g : Diagram V) (here other : V) :
    markAt g here other = false ↔ Ancestor g.directed here other := by
  classical
  by_cases reaches : Ancestor g.directed here other <;> simp [markAt, reaches]

theorem markAt_head_iff (g : Diagram V) (here other : V) :
    markAt g here other = true ↔ ¬ Ancestor g.directed here other := by
  classical
  by_cases reaches : Ancestor g.directed here other <;> simp [markAt, reaches]

private theorem no_cycle (acyclic : Acyclic g) {x y : V} (distinct : x ≠ y)
    (first : Ancestor g.directed x y) (last : Ancestor g.directed y x) : False := by
  cases first with
  | refl => exact distinct rfl
  | tail reaches edge => exact acyclic edge (ancestor_trans last reaches)

private theorem directed_projects (acyclic : Acyclic g) {x y : V} (edge : g.directed x y) :
    projectedDirected g x y := by
  have different : x ≠ y := by
    intro same
    subst y
    exact acyclic edge (.refl x)
  exact ⟨⟨false, true, [], .single different (.inl ⟨rfl, rfl, edge⟩)⟩,
    .tail (.refl x) edge⟩

private theorem transfer_ancestry {a b : Rel V} (edges : ∀ ⦃x y⦄, a x y → Ancestor b x y)
    {x y : V} (chain : Ancestor a x y) : Ancestor b x y := by
  induction chain with
  | refl => exact .refl _
  | tail _ edge ih => exact ancestor_trans ih (edges edge)

theorem projection_ancestry_iff (acyclic : Acyclic g) (projection : ProjectsTo g n) (x y : V) :
    Ancestor g.directed x y ↔ Ancestor n.directed x y := by
  constructor
  · apply transfer_ancestry
    intro p q edge
    exact .tail (.refl _) ((projection.directed p q).mp (directed_projects acyclic edge))
  · apply transfer_ancestry
    intro p q edge
    exact ((projection.directed p q).mpr edge).2

/-- An edge witness is an old collider walk whose internal vertices are
ancestral to one of its two endpoints. Endpoint marks come from that walk. -/
def Connector (g : Diagram V) (x : V) (a : Bool) (y : V) (b : Bool) : Prop :=
  ∃ inside, ColliderWalk g (EndpointAncestor g x y) x a y b inside

private theorem mapColliderAllowed {ok next : V → Prop}
    {x y : V} {a b : Bool} {inside : List V} (walk : ColliderWalk g ok x a y b inside)
    (map : ∀ v, ok v → next v) : ColliderWalk g next x a y b inside := by
  induction walk with
  | single mark => exact .single mark
  | prepend mark atY _ ih => exact .prepend mark (map _ atY) ih

private theorem Connector.reverse {x y : V} {a b : Bool} (segment : Connector g x a y b) :
    Connector g y b x a := by
  obtain ⟨previous, old⟩ := segment
  exact ⟨previous.reverse, mapColliderAllowed old.reverse (fun _ h => h.elim Or.inr Or.inl)⟩

private theorem tail_edge_is_directed {x y : V} {b : Bool}
    (edge : markedEdge g x false y b) : g.directed x y := by
  rcases edge with ⟨_, _, direct⟩ | ⟨impossible, _⟩ | ⟨impossible, _⟩
  · exact direct
  · cases impossible
  · cases impossible

private theorem Connector.tail_ancestor (acyclic : Acyclic g) {x y : V} {a b : Bool}
    (connector : Connector g x a y b) (tail : a = false) : Ancestor g.directed x y := by
  subst a
  obtain ⟨_, walk⟩ := connector
  cases walk with
  | single segment => exact .tail (.refl _) (tail_edge_is_directed segment)
  | prepend segment atNext _ =>
    have direct := tail_edge_is_directed segment
    exact atNext.elim (fun reverse => (acyclic direct reverse).elim)
      (fun forward => ancestor_trans (.tail (.refl _) direct) forward)

private theorem Connector.adjacency {x y : V} {a b : Bool} (segment : Connector g x a y b)
    (distinct : x ≠ y) : projectedAdj g x y := by
  obtain ⟨_, walk⟩ := segment
  obtain ⟨first, last, interior, simplified, _, _⟩ := simplify_collider_walk walk distinct
  exact ⟨first, last, interior, simplified⟩

private theorem Connector.projected_marked (acyclic : Acyclic g) (projection : ProjectsTo g n)
    {x y : V} {a b : Bool} (segment : Connector g x a y b) (different : x ≠ y) :
    markedEdge n x (markAt g x y) y (markAt g y x) := by
  classical
  by_cases forward : Ancestor g.directed x y
  · have notBack : ¬ Ancestor g.directed y x := no_cycle acyclic different forward
    have body : markedEdge n x false y true :=
      .inl ⟨rfl, rfl, (projection.directed x y).mp ⟨segment.adjacency different, forward⟩⟩
    simpa only [markAt, ite_eq_left forward, ite_eq_right notBack] using body
  · by_cases backward : Ancestor g.directed y x
    · have body : markedEdge n x true y false :=
        .inr (.inl ⟨rfl, rfl, (projection.directed y x).mp
          ⟨segment.reverse.adjacency (Ne.symm different), backward⟩⟩)
      simpa only [markAt, ite_eq_right forward, ite_eq_left backward] using body
    · have body : markedEdge n x true y true :=
        .inr (.inr ⟨rfl, rfl, (projection.bidirected x y).mp
          ⟨segment.adjacency different, forward, backward⟩⟩)
      simpa only [markAt, ite_eq_right forward, ite_eq_right backward] using body

/-- A pivot ancestral to one remaining neighbor can be removed when the
old witnesses enter and leave the pivot with heads. -/
private theorem Connector.joinAt {x pivot y : V} {a i o b : Bool}
    (before : Connector g x a pivot i) (after : Connector g pivot o y b)
    (heads : i = true ∧ o = true) (atPivot : EndpointAncestor g x y pivot) :
    Connector g x a y b := by
  obtain ⟨rfl, rfl⟩ := heads
  obtain ⟨front, first⟩ := before
  obtain ⟨back, last⟩ := after
  have lift (v : V) (reaches : Ancestor g.directed v pivot) : EndpointAncestor g x y v :=
    atPivot.imp (ancestor_trans reaches) (ancestor_trans reaches)
  have broughtFirst := mapColliderAllowed first (fun v h => h.elim Or.inl (lift v))
  have broughtLast := mapColliderAllowed last (fun v h => h.elim (lift v) Or.inr)
  exact ⟨_, broughtFirst.join rfl atPivot broughtLast⟩

/-- The surviving vertices still carry their original m-active turns.
Each of their intervening edges can already be a compressed connector. -/
inductive Trace (g : Diagram V) (condition : V → Prop) :
    V → Bool → V → Bool → List V → Prop
  | edge {x y : V} {a b : Bool} : Connector g x a y b → Trace g condition x a y b []
  | prepend {x y z : V} {a i o b : Bool} {rest : List V} :
    Connector g x a y i → ActiveAt g condition y i o →
    Trace g condition y o z b rest → Trace g condition x a z b (y :: rest)

private theorem trace_from_walk {x y : V} {a b : Bool} {inside : List V}
    (actual : MixedWalk g (ActiveAt g condition) x a y b inside) :
    Trace g condition x a y b inside := by
  induction actual with
  | edge mark => exact .edge ⟨[], .single mark⟩
  | prepend mark turn _ ih => exact .prepend ⟨[], .single mark⟩ turn ih

private theorem projected_turn_or_remove (acyclic : Acyclic g) (projection : ProjectsTo g n)
    {x y z : V} {a i o b : Bool} (previous : Connector g x a y i) (following : Connector g y o z b)
    (turn : ActiveAt g condition y i o) :
    ActiveAt n condition y (markAt g y x) (markAt g y z) ∨ Connector g x a z b := by
  classical
  by_cases opens : markAt g y x = true ∧ markAt g y z = true
  · have oldFirst : i = true := by
      cases i with
      | true => rfl
      | false => exact ((markAt_head_iff g y x).mp opens.1
          (previous.reverse.tail_ancestor acyclic rfl)).elim
    have oldSecond : o = true := by
      cases o with
      | true => rfl
      | false => exact ((markAt_head_iff g y z).mp opens.2
          (following.tail_ancestor acyclic rfl)).elim
    obtain ⟨observed, included, reaches⟩ := turn.1 ⟨oldFirst, oldSecond⟩
    exact Or.inl ⟨fun _ => ⟨observed, included, (projection_ancestry_iff acyclic projection y observed).mp reaches⟩,
      fun missing => (missing opens).elim⟩
  · by_cases blocks : condition y
    · have beforeHeads : i = true ∧ o = true :=
        Classical.byContradiction (fun lacks => turn.2 lacks blocks)
      have pivotAncestor : EndpointAncestor g x z y := by
        by_cases previousAncestor : Ancestor g.directed y x
        · exact Or.inl previousAncestor
        · by_cases followingAncestor : Ancestor g.directed y z
          · exact Or.inr followingAncestor
          · exact (opens ⟨(markAt_head_iff g _ _).mpr previousAncestor,
              (markAt_head_iff g _ _).mpr followingAncestor⟩).elim
      exact Or.inr (previous.joinAt following beforeHeads pivotAncestor)
    · exact Or.inl ⟨fun both => (opens both).elim, fun _ => blocks⟩

private def firstAlong (target : V) : List V → V
  | [] => target
  | next :: _ => next

private def lastAlong (source : V) : List V → V
  | [] => source
  | next :: others => lastAlong next others

private def ProjectsExactly (g n : Diagram V) (condition : V → Prop) (x y : V)
    (inside : List V) : Prop :=
  MixedWalk n (ActiveAt n condition) x (markAt g x (firstAlong y inside))
    y (markAt g y (lastAlong x inside)) inside

private def ShorterTrace (g : Diagram V) (condition : V → Prop) (x : V) (a : Bool)
    (y : V) (b : Bool) (inside : List V) : Prop :=
  ∃ shorter, shorter.length < inside.length ∧
    Trace g condition x a y b shorter ∧ (x :: (shorter ++ [y])).Nodup ∧
      (∀ v ∈ shorter, v ∈ inside)

private theorem nodup_drop_second {x y : V} {tail : List V}
    (whole : (x :: y :: tail).Nodup) : (x :: tail).Nodup :=
  List.nodup_cons.mpr ⟨fun mem => (List.nodup_cons.mp whole).1 (List.mem_cons_of_mem _ mem),
    (List.nodup_cons.mp (List.nodup_cons.mp whole).2).2⟩

private theorem Trace.step (acyclic : Acyclic g) (projection : ProjectsTo g n)
    {x y : V} {a b : Bool} {inside : List V} (trace : Trace g condition x a y b inside)
    (simple : (x :: (inside ++ [y])).Nodup) :
    ProjectsExactly g n condition x y inside ∨ ShorterTrace g condition x a y b inside := by
  induction trace with
  | edge segment =>
    have different := fun same => (List.nodup_cons.mp simple).1 (List.mem_singleton.mpr same)
    exact Or.inl (.edge (segment.projected_marked acyclic projection different))
  | @prepend x mid stop a i o b rest first turn suffix ih =>
    have unique := List.nodup_cons.mp simple
    have different : x ≠ mid := fun same => unique.1 (List.mem_cons.mpr (Or.inl same))
    rcases ih unique.2 with converted | ⟨smaller, shorter, newTail, tailUnique, contained⟩
    · cases suffix with
      | edge second =>
        rcases projected_turn_or_remove acyclic projection first second turn with okay | shortcut
        · exact Or.inl (.prepend (first.projected_marked acyclic projection different) okay converted)
        · exact Or.inr ⟨[], Nat.zero_lt_succ _, .edge shortcut, nodup_drop_second simple,
            fun _ mem => (List.not_mem_nil mem).elim⟩
      | @prepend _ next _ _ incoming outgoing _ tail second nextTurn last =>
        rcases projected_turn_or_remove acyclic projection first second turn with okay | shortcut
        · exact Or.inl (.prepend (first.projected_marked acyclic projection different) okay converted)
        · exact Or.inr ⟨next :: tail, Nat.lt_succ_self _, .prepend shortcut nextTurn last,
            nodup_drop_second simple, fun _ mem => List.mem_cons_of_mem _ mem⟩
    · have mainUnique : (x :: mid :: (smaller ++ [stop])).Nodup := by
        refine List.nodup_cons.mpr ⟨?_, tailUnique⟩
        intro mem
        apply unique.1
        rcases List.mem_cons.mp mem with atMid | elsewhere
        · exact List.mem_cons.mpr (Or.inl atMid)
        · apply List.mem_cons_of_mem
          exact (List.mem_append.mp elsewhere).elim
            (fun inShorter => List.mem_append_left _ (contained x inShorter))
            (List.mem_append_right _)
      refine Or.inr ⟨mid :: smaller, Nat.succ_lt_succ shorter, .prepend first turn newTail,
        mainUnique, ?_⟩
      intro v mem
      exact (List.mem_cons.mp mem).elim
        (fun atMid => List.mem_cons.mpr (Or.inl atMid))
        (fun inShorter => List.mem_cons_of_mem _ (contained v inShorter))

private theorem trace_connects_projected (acyclic : Acyclic g) (projection : ProjectsTo g n)
    {x y : V} {a b : Bool} {inside : List V} (trace : Trace g condition x a y b inside)
    (simple : (x :: (inside ++ [y])).Nodup) : MConnected n condition x y := by
  suffices goal : ∀ len, ∀ vertices : List V,
      vertices.length = len → Trace g condition x a y b vertices →
      (x :: (vertices ++ [y])).Nodup → MConnected n condition x y from
    goal inside.length inside rfl trace simple
  intro len
  refine Nat.lt_wfRel.wf.induction (C := fun count => ∀ vertices : List V,
    vertices.length = count → Trace g condition x a y b vertices →
    (x :: (vertices ++ [y])).Nodup → MConnected n condition x y) len ?_
  intro len ih vertices count trace simple
  rcases trace.step acyclic projection simple with already | ⟨shorter, decreases, step, simple', _⟩
  · exact ⟨_, _, vertices, already, simple⟩
  · exact ih shorter.length (count ▸ decreases) shorter rfl step simple'

/-- Every m-connected pair remains connected after maximal projection.
This direction is valid for arbitrary conditioning in a bow-allowing
acyclic directed–bidirected graph. -/
theorem mconnected_of_projection (acyclic : Acyclic g) (projection : ProjectsTo g n)
    {s t : V} (connected : MConnected g condition s t) : MConnected n condition s t := by
  obtain ⟨a, b, inside, old, simple⟩ := connected
  exact trace_connects_projected acyclic projection (trace_from_walk old) simple

/-- The particular direction of projection's separation theorem used in
the PAG mark-change proof follows from the direct trace argument. -/
theorem old_completion_projects_mconnection {s t : V} (acyclic : Acyclic g)
    (projection : ProjectsTo g n) (connected : MConnected (completion g) condition s t) :
    MConnected n condition s t := by
  obtain ⟨dir, bi⟩ := completion_preserves_projection g acyclic
  apply mconnected_of_projection (completion_acyclic g acyclic) _ connected
  exact ⟨fun x y => (completion_projectedAdj_iff g acyclic x y).trans (projection.adjacency x y),
    fun x y => (dir x y).trans (projection.directed x y),
    fun x y => (bi x y).trans (projection.bidirected x y)⟩

/-- One-mark projection transfer without a projection-preservation premise.
Markov equivalence of the old and new MAGs remains the lemma's own premise. -/
theorem one_mark_extension_direct {m : Diagram V} {a b : V}
    (acyclic : Acyclic g) (projection : ProjectsTo g n) (targetMAG : BaseMAG m)
    (change : ChangesMark n m a b) (equivalent : MarkovEquivalent n m) :
    Acyclic (addDirected g a b) ∧ ProjectsTo (addDirected g a b) m := by
  apply one_mark_extension acyclic projection targetMAG change
  rintro s t nonedge ⟨first, last, inside, path⟩
  have different : s ≠ t := by
    cases path with
    | single distinct _ => exact distinct
    | prepend _ distinct _ _ _ _ => exact distinct
  have notSource : ¬ AncestorSeparator m s t s := fun self => self.2.1 rfl
  have notTarget : ¬ AncestorSeparator m s t t := fun self => self.2.2 rfl
  exact baseMAG_ancestor_separator targetMAG nonedge
    ((equivalent s t (AncestorSeparator m s t) different notSource notTarget).mp
      (old_completion_projects_mconnection acyclic projection (old_collider_path_active path)))

#print axioms projection_ancestry_iff
#print axioms mconnected_of_projection
#print axioms old_completion_projects_mconnection
#print axioms one_mark_extension_direct

end CtfLean.ProjectionMConnection
