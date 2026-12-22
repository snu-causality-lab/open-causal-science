import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.MixedGraphs.MAGMarkExtension

/-!
# The ancestral separator and one-mark transfer

An m-active mixed path chooses its edge marks explicitly. Every collider has
a directed path to a conditioned vertex (possibly itself), and every
noncollider lies outside the conditioning set. The target MAG's ancestral
separator follows by tracing a tail at each noncollider. The only graph
theorem still assumed in the transfer adapter is preservation of these
separations by the completed diagram's maximal ancestral projection.
-/

namespace CtfLean.MSeparation

open BowDownward LatentProjection MaximalProjectionCompletion MAGMarkExtension

variable {V : Type} {g : Diagram V}

/-- A marked walk with an arbitrary local condition on its interior. -/
inductive MixedWalk (g : Diagram V) (allowed : V → Bool → Bool → Prop) :
    V → Bool → V → Bool → List V → Prop
  | edge {x y : V} {a b : Bool} : markedEdge g x a y b → MixedWalk g allowed x a y b []
  | prepend {x y z : V} {a incoming outgoing b : Bool} {rest : List V} :
    markedEdge g x a y incoming → allowed y incoming outgoing →
    MixedWalk g allowed y outgoing z b rest → MixedWalk g allowed x a z b (y :: rest)

theorem MixedWalk.join {ok : V → Bool → Bool → Prop} {x y z : V} {a i o b : Bool}
    {front back : List V} (before : MixedWalk g ok x a y i front)
    (turn : ok y i o) (after : MixedWalk g ok y o z b back) :
    MixedWalk g ok x a z b (front ++ y :: back) := by
  induction before with
  | edge e => exact .prepend e turn after
  | prepend e acceptable _ ih => exact .prepend e acceptable (ih turn after)

private theorem flip_mark {x y : V} {a b : Bool} (edge : markedEdge g x a y b) :
    markedEdge g y b x a := by
  rcases edge with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩
  · exact .inr (.inl ⟨rfl, rfl, h⟩)
  · exact .inl ⟨rfl, rfl, h⟩
  · exact .inr (.inr ⟨rfl, rfl, h.elim Or.inr Or.inl⟩)

theorem MixedWalk.reverse {ok : V → Bool → Bool → Prop} {x y : V} {a b : Bool} {inside : List V}
    (path : MixedWalk g ok x a y b inside) :
    MixedWalk g (fun v i o => ok v o i) y b x a inside.reverse := by
  induction path with
  | edge mark => exact .edge (flip_mark mark)
  | prepend mark allowed _ ih =>
    simpa only [List.reverse_cons] using ih.join allowed (.edge (flip_mark mark))

theorem MixedWalk.mapInterior {old new : V → Bool → Bool → Prop} {x y : V}
    {a b : Bool} {inside : List V} (path : MixedWalk g old x a y b inside)
    (preserves : ∀ v ∈ inside, ∀ i o, old v i o → new v i o) :
    MixedWalk g new x a y b inside := by
  induction path with
  | edge mark => exact .edge mark
  | prepend mark allowed _ ih =>
    exact .prepend mark (preserves _ List.mem_cons_self _ _ allowed)
      (ih (fun v mem => preserves v (List.mem_cons_of_mem _ mem)))

/-- Split a marked walk at an interior occurrence; the two paths may share
other vertices. Both marks at the specified occurrence are retained. -/
theorem MixedWalk.split {ok : V → Bool → Bool → Prop} {x y v : V}
    {a b : Bool} {inside : List V} (path : MixedWalk g ok x a y b inside)
    (member : v ∈ inside) :
    ∃ i o front back, inside = front ++ v :: back ∧
      MixedWalk g ok x a v i front ∧ ok v i o ∧ MixedWalk g ok v o y b back := by
  induction path with
  | edge _ => exact (List.not_mem_nil member).elim
  | prepend mark allowed suffix ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨_, _, [], _, rfl, .edge mark, allowed, suffix⟩
    · obtain ⟨i, o, front, back, shape, earlier, atVertex, rest⟩ := ih later
      exact ⟨i, o, _ :: front, back, congrArg (List.cons _) shape,
        .prepend mark allowed earlier, atVertex, rest⟩

def ColliderAt (ok : V → Prop) (v : V) (incoming outgoing : Bool) : Prop :=
  incoming = true ∧ outgoing = true ∧ ok v

private theorem collider_walk_and_distinct {ok : V → Prop} {x y : V} {a b : Bool} {inside : List V}
    (path : ColliderPath g ok x a y b inside) :
    MixedWalk g (ColliderAt ok) x a y b inside ∧ (x :: (inside ++ [y])).Nodup := by
  induction path with
  | single distinct mark => exact ⟨.edge mark, by simp [distinct]⟩
  | prepend first last fresh mark allowed _ ih =>
    refine ⟨.prepend mark ⟨rfl, rfl, allowed⟩ ih.1, List.nodup_cons.mpr ⟨?_, ih.2⟩⟩
    intro contains
    rcases List.mem_cons.mp contains with head | tail
    · exact first head
    · rcases List.mem_append.mp tail with middle | lastMem
      · exact fresh middle
      · exact last (List.mem_singleton.mp lastMem)

private theorem collider_path_of_walk {ok : V → Prop} {x y : V} {a b : Bool} {inside : List V}
    (path : MixedWalk g (ColliderAt ok) x a y b inside)
    (simple : (x :: (inside ++ [y])).Nodup) : ColliderPath g ok x a y b inside := by
  induction path with
  | edge mark =>
    exact .single (fun same => (List.nodup_cons.mp simple).1 (List.mem_singleton.mpr same)) mark
  | prepend mark allowed _ ih =>
    have h := List.nodup_cons.mp simple
    obtain ⟨rfl, rfl, acceptable⟩ := allowed
    exact .prepend
      (fun e => h.1 (List.mem_cons.mpr (Or.inl e)))
      (fun e => h.1 (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton.mpr e))))
      (fun mem => h.1 (List.mem_cons_of_mem _ (List.mem_append_left _ mem)))
      mark acceptable (ih h.2)

def AncestorOfCondition (g : Diagram V) (condition : V → Prop) (v : V) : Prop :=
  ∃ conditioned, condition conditioned ∧ Ancestor g.directed v conditioned

def ActiveAt (g : Diagram V) (condition : V → Prop) (v : V) (i o : Bool) : Prop :=
  (i = true ∧ o = true → AncestorOfCondition g condition v) ∧
  (¬ (i = true ∧ o = true) → ¬ condition v)

def ActiveWalk (g : Diagram V) (condition : V → Prop) (s t : V) : Prop :=
  ∃ a b inside, MixedWalk g (ActiveAt g condition) s a t b inside

def MConnected (g : Diagram V) (condition : V → Prop) (s t : V) : Prop :=
  ∃ a b inside, MixedWalk g (ActiveAt g condition) s a t b inside ∧ (s :: (inside ++ [t])).Nodup

def MSeparated (g : Diagram V) (condition : V → Prop) (s t : V) : Prop :=
  ¬ MConnected g condition s t

/-- The pairwise graphical meaning of Markov equivalence. Only conditioning
sets disjoint from both distinct endpoints are compared. -/
def MarkovEquivalent (g h : Diagram V) : Prop :=
  ∀ s t (condition : V → Prop), s ≠ t → ¬ condition s → ¬ condition t →
    (MConnected g condition s t ↔ MConnected h condition s t)

theorem MixedWalk.reverse_active {condition : V → Prop} {x y : V} {a b : Bool} {inside : List V}
    (path : MixedWalk g (ActiveAt g condition) x a y b inside) :
    MixedWalk g (ActiveAt g condition) y b x a inside.reverse :=
  path.reverse.mapInterior (fun _ _ _ _ h =>
    ⟨fun both => h.1 ⟨both.2, both.1⟩, fun missing => h.2 (fun both => missing ⟨both.2, both.1⟩)⟩)

private theorem forward_of_tail {x y : V} {b : Bool}
    (edge : markedEdge g x false y b) : b = true ∧ g.directed x y := by
  rcases edge with ⟨_, head, directed⟩ | ⟨contradiction, _⟩ | ⟨contradiction, _⟩
  · exact ⟨head, directed⟩
  · cases contradiction
  · cases contradiction

/-- Starting along a tail on an active walk, keep following directed steps
until reaching its endpoint or the first active collider. -/
theorem tail_reaches_endpoint_or_condition {condition : V → Prop} {x y : V} {a b : Bool}
    {inside : List V} (path : MixedWalk g (ActiveAt g condition) x a y b inside)
    (tail : a = false) : Ancestor g.directed x y ∨ AncestorOfCondition g condition x := by
  induction path with
  | @edge x' y' head tailAtEnd mark =>
    subst head
    exact Or.inl (.tail (.refl _) (forward_of_tail mark).2)
  | @prepend x next stop a incoming outgoing b inside mark atNext suffix ih =>
    subst a
    obtain ⟨rfl, step⟩ := forward_of_tail mark
    have reachesNext := Ancestor.tail (.refl x) step
    cases outgoing with
    | true =>
      obtain ⟨conditioned, member, opened⟩ := atNext.1 ⟨rfl, rfl⟩
      exact Or.inr ⟨conditioned, member, ancestor_trans reachesNext opened⟩
    | false =>
      rcases ih rfl with ends | ⟨conditioned, member, opened⟩
      · exact Or.inl (ancestor_trans reachesNext ends)
      · exact Or.inr ⟨conditioned, member, ancestor_trans reachesNext opened⟩

/-- Every internal vertex of an active walk is ancestral to an endpoint
or to the conditioning set. -/
theorem active_interior_ancestry {condition : V → Prop} {s t v : V} {a b : Bool}
    {inside : List V} (path : MixedWalk g (ActiveAt g condition) s a t b inside)
    (member : v ∈ inside) :
    EndpointAncestor g s t v ∨ AncestorOfCondition g condition v := by
  obtain ⟨i, o, front, back, shape, before, active, after⟩ := path.split member
  cases i with
  | false =>
    exact (tail_reaches_endpoint_or_condition before.reverse_active rfl).imp Or.inl (fun h => h)
  | true =>
    cases o with
    | false =>
      exact (tail_reaches_endpoint_or_condition after rfl).imp Or.inr (fun h => h)
    | true => exact Or.inr (active.1 ⟨rfl, rfl⟩)

def AncestorSeparator (g : Diagram V) (s t v : V) : Prop :=
  EndpointAncestor g s t v ∧ v ≠ s ∧ v ≠ t

private theorem avoids_endpoints_of_simple {x y v : V} {inside : List V}
    (simple : (x :: (inside ++ [y])).Nodup) (mem : v ∈ inside) : v ≠ x ∧ v ≠ y := by
  have first := (List.nodup_cons.mp simple).1
  have rest := (List.nodup_cons.mp simple).2
  constructor
  · intro same
    subst v
    exact first (List.mem_append_left _ mem)
  · intro same
    subst v
    exact (List.nodup_append.mp rest).2.2 _ mem _ List.mem_cons_self rfl

private theorem active_colliders_at_separator {s t : V} {a b : Bool} {inside : List V}
    (path : MixedWalk g (ActiveAt g (AncestorSeparator g s t)) s a t b inside)
    (simple : (s :: (inside ++ [t])).Nodup) :
    ColliderPath g (EndpointAncestor g s t) s a t b inside := by
  apply collider_path_of_walk _ simple
  apply path.mapInterior
  intro v mem i o active
  have ancestral : EndpointAncestor g s t v := by
    rcases active_interior_ancestry path mem with direct | ⟨conditioned, belongs, reaches⟩
    · exact direct
    · exact belongs.1.imp (ancestor_trans reaches) (ancestor_trans reaches)
  have inSeparator : AncestorSeparator g s t v :=
    ⟨ancestral, avoids_endpoints_of_simple simple mem⟩
  have both : i = true ∧ o = true := Classical.byContradiction fun absent =>
    active.2 absent inSeparator
  exact ⟨both.1, both.2, ancestral⟩

/-- At the ancestral separator an active path is precisely an inducing path,
for the same actual endpoint marks and interior vertices. -/
theorem active_at_ancestor_separator_iff (g : Diagram V) (s t : V) :
    MConnected g (AncestorSeparator g s t) s t ↔ projectedAdj g s t := by
  constructor
  · rintro ⟨a, b, inside, active, simple⟩
    exact ⟨a, b, inside, active_colliders_at_separator active simple⟩
  · rintro ⟨a, b, inside, genuine⟩
    obtain ⟨path, simple⟩ := collider_walk_and_distinct genuine
    refine ⟨a, b, inside, path.mapInterior ?_, simple⟩
    intro v mem i o ⟨left, right, ancestral⟩
    exact ⟨fun _ => ⟨v, ⟨ancestral, avoids_endpoints_of_simple simple mem⟩, .refl v⟩,
      fun absent => (absent ⟨left, right⟩).elim⟩

/-- An explicit proof of the MAG ancestral separator, without needing the
literature corollary as a formal premise. -/
theorem baseMAG_ancestor_separator (mag : BaseMAG g) {s t : V} (nonedge : ¬ GraphAdj g s t) :
    MSeparated g (AncestorSeparator g s t) s t := fun connected =>
  nonedge (mag.maximal s t ((active_at_ancestor_separator_iff g s t).mp connected))

/-- The old path from the mark-replacement argument is active at the
target's conditioning set: its internal colliders are themselves conditioned. -/
theorem old_collider_path_active {old target : Diagram V} {s t : V} {a b : Bool}
    {inside : List V} (path : ColliderPath old (EndpointAncestor target s t) s a t b inside) :
    MConnected old (AncestorSeparator target s t) s t := by
  obtain ⟨walk, simple⟩ := collider_walk_and_distinct path
  refine ⟨a, b, inside, walk.mapInterior ?_, simple⟩
  intro v mem i o ⟨left, right, ancestral⟩
  exact ⟨fun _ => ⟨v, ⟨ancestral, avoids_endpoints_of_simple simple mem⟩, .refl v⟩,
    fun absent => (absent ⟨left, right⟩).elim⟩

theorem blocks_old_colliders_of_markov_equivalence {old target : Diagram V}
    (targetMAG : BaseMAG target) (equivalent : MarkovEquivalent old target) :
    BlocksOldColliderPaths old target := by
  rintro s t nonedge ⟨a, b, inside, path⟩
  have distinct : s ≠ t := by
    cases path with
    | single distinct _ => exact distinct
    | prepend _ distinct _ _ _ _ => exact distinct
  have noSource : ¬ AncestorSeparator target s t s := fun self => self.2.1 rfl
  have noTarget : ¬ AncestorSeparator target s t t := fun self => self.2.2 rfl
  exact baseMAG_ancestor_separator targetMAG nonedge
    ((equivalent s t (AncestorSeparator target s t) distinct noSource noTarget).mp
      (old_collider_path_active path))

/-- Markov equivalence with the target and preservation of separation by
maximal projection discharge the graph premise in the mark-transfer proof. -/
theorem one_mark_extension_via_separation {old n m : Diagram V} {a b : V}
    (acyclic : Acyclic old) (projection : ProjectsTo old n) (targetMAG : BaseMAG m)
    (change : ChangesMark n m a b)
    (projection_preserves_separation : MarkovEquivalent (completion old) n)
    (magEquivalent : MarkovEquivalent n m) :
    Acyclic (addDirected old a b) ∧ ProjectsTo (addDirected old a b) m := by
  apply one_mark_extension acyclic projection targetMAG change
  apply blocks_old_colliders_of_markov_equivalence targetMAG
  intro s t condition distinct noSource noTarget
  exact (projection_preserves_separation s t condition distinct noSource noTarget).trans
    (magEquivalent s t condition distinct noSource noTarget)

#print axioms tail_reaches_endpoint_or_condition
#print axioms active_at_ancestor_separator_iff
#print axioms baseMAG_ancestor_separator
#print axioms blocks_old_colliders_of_markov_equivalence
#print axioms one_mark_extension_via_separation

end CtfLean.MSeparation
