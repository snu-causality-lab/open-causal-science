import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.MixedGraphs.LatentProjection
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.MixedGraphs.MaximalProjectionCompletion

/-!
# One equivalence-preserving MAG mark change

The formal proof isolates the separation premise used in PAG
`lem:general-mag-mark-extension`: for a nonedge of the target MAG, conditioning
on its endpoint ancestors blocks collider paths in the completed old
diagram. This is the particular consequence of Markov equivalence and
preservation of m-separation used by the manuscript. The module proves the
remaining graph implication and does not formalize the cited separation theorem.
-/

namespace CtfLean.MAGMarkExtension

open BowDownward LatentProjection MaximalProjectionCompletion

variable {V : Type} {g n m : Diagram V} {a b : V}

def addDirected (g : Diagram V) (a b : V) : Diagram V :=
  ⟨fun x y => g.directed x y ∨ (x = a ∧ y = b), g.bidirected⟩

structure ProjectsTo (g mag : Diagram V) : Prop where
  adjacency : ∀ s t, projectedAdj g s t ↔ GraphAdj mag s t
  directed : ∀ s t, projectedDirected g s t ↔ mag.directed s t
  bidirected : ∀ s t, projectedBidirected g s t ↔ Spouses mag s t

structure ChangesMark (n m : Diagram V) (a b : V) : Prop where
  before : Spouses n a b
  directed : ∀ s t, m.directed s t ↔ n.directed s t ∨ (s = a ∧ t = b)
  sameSkeleton : ∀ s t, GraphAdj n s t ↔ GraphAdj m s t

abbrev EndpointAncestor (g : Diagram V) (s t v : V) : Prop :=
  Ancestor g.directed v s ∨ Ancestor g.directed v t

/-- Only collider paths from the original completed diagram are needed
for the separation argument. Their simple interiors exclude the endpoints. -/
def BlocksOldColliderPaths (old target : Diagram V) : Prop :=
  ∀ s t, ¬ GraphAdj target s t →
    ¬ ∃ a b internal, ColliderPath old (EndpointAncestor target s t) s a t b internal

private theorem ancestor_transfer {left right : Rel V}
    (included : ∀ ⦃s t⦄, left s t → Ancestor right s t)
    {x y : V} (path : Ancestor left x y) : Ancestor right x y := by
  induction path with
  | refl => exact .refl _
  | tail _ edge ih => exact ancestor_trans ih (included edge)

private theorem path_ancestry_map {diagram : Diagram V} {base next : V → Prop}
    (go : ∀ v, base v → next v) {x y : V} {a b : Bool} {interior : List V}
    (path : ColliderPath diagram base x a y b interior) : ColliderPath diagram next x a y b interior := by
  induction path with
  | single distinct edge => exact .single distinct edge
  | prepend distinct ending fresh edge allowed _ ih =>
    exact .prepend distinct ending fresh edge (go _ allowed) ih

private theorem projected_adj_mono {left right : Diagram V}
    (dir : Subrel left.directed right.directed) (bi : Subrel left.bidirected right.bidirected)
    {x y : V} (projection : projectedAdj left x y) : projectedAdj right x y := by
  obtain ⟨a, b, interior, path⟩ := projection
  refine ⟨a, b, interior, path_ancestry_map ?_ (path.mono dir bi)⟩
  intro v before
  exact before.imp (ancestor_transfer (fun _ _ edge => .tail (.refl _) (dir edge)))
    (ancestor_transfer (fun _ _ edge => .tail (.refl _) (dir edge)))

private theorem directed_edge_projects (acyclic : Acyclic g) {x y : V} (edge : g.directed x y) :
    projectedDirected g x y := by
  have distinct : x ≠ y := by
    intro same
    subst y
    exact acyclic edge (.refl x)
  exact ⟨⟨false, true, [], .single distinct (.inl ⟨rfl, rfl, edge⟩)⟩, .tail (.refl _) edge⟩

private theorem completed_directed_iff (acyclic : Acyclic g) (projects : ProjectsTo g n)
    (x y : V) : (completion g).directed x y ↔ n.directed x y := by
  constructor
  · rintro (edge | projected)
    · exact (projects.directed x y).mp (directed_edge_projects acyclic edge)
    · exact (projects.directed x y).mp projected
  · intro nEdge
    exact Or.inr ((projects.directed x y).mpr nEdge)

private theorem added_to_completion_directed_iff (acyclic : Acyclic g) (projects : ProjectsTo g n)
    (change : ChangesMark n m a b) (x y : V) :
    (addDirected (completion g) a b).directed x y ↔ m.directed x y :=
  (or_congr (completed_directed_iff acyclic projects x y) Iff.rfl).trans (change.directed x y).symm

theorem added_directed_ancestry_iff (acyclic : Acyclic g) (projects : ProjectsTo g n)
    (change : ChangesMark n m a b) (x y : V) :
    Ancestor (addDirected g a b).directed x y ↔ Ancestor m.directed x y := by
  constructor
  · apply ancestor_transfer
    intro p q step
    apply Ancestor.tail (.refl p)
    apply (added_to_completion_directed_iff acyclic projects change p q).mp
    exact step.elim (fun before => Or.inl (Or.inl before)) Or.inr
  · apply ancestor_transfer
    intro p q step
    obtain ((old | projected) | extra) :=
      (added_to_completion_directed_iff acyclic projects change p q).mpr step
    · exact .tail (.refl p) (Or.inl old)
    · exact ancestor_transfer (fun x _ h => .tail (.refl x) (Or.inl h)) projected.2
    · exact .tail (.refl p) (Or.inr extra)

/-- Replacing the added arrow by its old bidirected edge never deletes an
arrowhead. At an endpoint it can add one. -/
private theorem edge_restore {base : Diagram V} (spouses : Spouses base a b)
    {x y : V} {p q : Bool} (edge : markedEdge (addDirected base a b) x p y q) :
    ∃ p' q', markedEdge base x p' y q' ∧ (p = true → p' = true) ∧ (q = true → q' = true) := by
  rcases edge with ⟨rfl, rfl, forward | added⟩ | ⟨rfl, rfl, backward | added⟩ |
    ⟨rfl, rfl, original⟩
  · exact ⟨false, true, .inl ⟨rfl, rfl, forward⟩, fun h => h, fun h => h⟩
  · obtain ⟨rfl, rfl⟩ := added
    exact ⟨true, true, .inr (.inr ⟨rfl, rfl, spouses⟩), fun _ => rfl, fun _ => rfl⟩
  · exact ⟨true, false, .inr (.inl ⟨rfl, rfl, backward⟩), fun h => h, fun h => h⟩
  · obtain ⟨rfl, rfl⟩ := added
    exact ⟨true, true, .inr (.inr ⟨rfl, rfl, spouses.elim Or.inr Or.inl⟩),
      fun _ => rfl, fun _ => rfl⟩
  · exact ⟨true, true, .inr (.inr ⟨rfl, rfl, original⟩), fun h => h, fun h => h⟩

/-- The old bidirected edge restores a simple path with exactly the same
vertices and all of its interior colliders. -/
theorem restore_collider_path {base : Diagram V} {ok : V → Prop}
    (spouses : Spouses base a b) {x y : V} {p q : Bool} {internal : List V}
    (path : ColliderPath (addDirected base a b) ok x p y q internal) :
    ∃ p' q', ColliderPath base ok x p' y q' internal ∧ (p = true → p' = true) ∧
      (q = true → q' = true) := by
  induction path with
  | single distinct edge =>
    obtain ⟨start, finish, restored, keepsFirst, keepsLast⟩ := edge_restore spouses edge
    exact ⟨start, finish, .single distinct restored, keepsFirst, keepsLast⟩
  | prepend first last fresh edge acceptable _ ih =>
    obtain ⟨start, mid, restored, keepsFirst, keepsMid⟩ := edge_restore spouses edge
    obtain ⟨head, finish, tail, keepsHead, keepsLast⟩ := ih
    have midHead : mid = true := keepsMid rfl
    have nextHead : head = true := keepsHead rfl
    subst mid
    subst head
    exact ⟨start, finish, .prepend first last fresh restored acceptable tail, keepsFirst, keepsLast⟩

private theorem upper_no_new_adjacency (acyclic : Acyclic g) (projects : ProjectsTo g n)
    (change : ChangesMark n m a b) (blocked : BlocksOldColliderPaths (completion g) m)
    {s t : V} (added : projectedAdj (addDirected (completion g) a b) s t) : GraphAdj m s t := by
  apply Classical.byContradiction
  intro notAdjacent
  obtain ⟨first, last, internal, path⟩ := added
  have oldSpouse : Spouses (completion g) a b :=
    Or.inl (Or.inr ((projects.bidirected a b).mpr change.before))
  have ancestry : ∀ ⦃x y⦄, Ancestor (addDirected (completion g) a b).directed x y →
      Ancestor m.directed x y := by
    intro x y path
    exact ancestor_transfer
      (fun p q edge => .tail (.refl p)
        ((added_to_completion_directed_iff acyclic projects change p q).mp edge)) path
  have transported : ColliderPath (addDirected (completion g) a b) (EndpointAncestor m s t)
      s first t last internal :=
    path_ancestry_map (fun _ h => h.imp (fun reach => ancestry reach) (fun reach => ancestry reach)) path
  obtain ⟨start, stop, restored, _, _⟩ := restore_collider_path oldSpouse transported
  exact blocked s t notAdjacent ⟨start, stop, internal, restored⟩

/-- Under the separation premise, adding the specified arrow to the
original diagram gives exactly the target maximal ancestral projection. -/
theorem one_mark_extension (acyclic : Acyclic g) (oldProj : ProjectsTo g n)
    (targetMAG : BaseMAG m) (change : ChangesMark n m a b)
    (blocked : BlocksOldColliderPaths (completion g) m) :
    Acyclic (addDirected g a b) ∧ ProjectsTo (addDirected g a b) m := by
  have sameAnc := added_directed_ancestry_iff acyclic oldProj change
  have directedSub : Subrel (addDirected g a b).directed m.directed := fun {x y} edge =>
    (added_to_completion_directed_iff acyclic oldProj change x y).mp
      (edge.elim (fun prior => Or.inl (Or.inl prior)) Or.inr)
  have sameAdj : ∀ s t, projectedAdj (addDirected g a b) s t ↔ GraphAdj m s t := by
    intro s t
    constructor
    · intro projected
      have upper := projected_adj_mono
        (left := addDirected g a b) (right := addDirected (completion g) a b)
        (fun _ _ h => h.elim (fun edge => Or.inl (Or.inl edge)) Or.inr)
        (fun _ _ edge => Or.inl edge) projected
      exact upper_no_new_adjacency acyclic oldProj change blocked upper
    · intro edge
      have old := (oldProj.adjacency s t).mpr ((change.sameSkeleton s t).mpr edge)
      exact projected_adj_mono (left := g) (right := addDirected g a b)
        (fun _ _ h => Or.inl h) (fun _ _ h => h) old
  refine ⟨fun {s t} edge backward => targetMAG.acyclic s t (directedSub edge)
    ((sameAnc t s).mp backward), ⟨sameAdj, ?_, ?_⟩⟩
  · intro s t
    exact (and_congr (sameAdj s t) (sameAnc s t)).trans
      ((and_congr (base_dag_adj_iff targetMAG s t) (observed_ancestor_iff m s t)).symm.trans
        (base_dag_directed_iff targetMAG s t))
  · intro s t
    exact (and_congr (sameAdj s t)
      (and_congr (not_congr (sameAnc s t)) (not_congr (sameAnc t s)))).trans
      ((and_congr (base_dag_adj_iff targetMAG s t)
        (and_congr (not_congr (observed_ancestor_iff m s t))
          (not_congr (observed_ancestor_iff m t s)))).symm.trans
        (base_dag_bidirected_iff targetMAG s t))

#print axioms added_directed_ancestry_iff
#print axioms restore_collider_path
#print axioms one_mark_extension

end CtfLean.MAGMarkExtension
