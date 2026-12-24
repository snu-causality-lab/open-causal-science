import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.AridCompletionReduction
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.LEGRanking

/-! Dense connectedness of an acyclic mixed graph implies an inducing
adjacency. The proof uses only the nonfixable vertices of its reachable
closures. -/

namespace CtfLean.AridInducingPaths

open BowDownward LatentProjection MaximalProjectionCompletion FiniteExogenous
open MAGMarkExtension LEGMarkSelection LEGMarkSchedule FiniteProjectionCover LEGRanking

variable {V : Type} {g arid mag : Diagram V}

abbrev WithinSpouse (g : Diagram V) (closure : V → Prop) : Rel V :=
  fun x y => closure x ∧ closure y ∧ Spouses g x y

/-- If a nonseed member of a reachable closure were fixable, that set
would fail the definition of reachable closure. A nonfixable vertex
has a proper descendant in its district. This specification only uses
its ancestry in the full graph, which follows from the induced path. -/
structure ClosedUnderUnfixedDistrict (g : Diagram V) (seed closure : V → Prop) : Prop where
  includes : ∀ x, seed x → closure x
  nonfixable : ∀ x, closure x → ¬ seed x →
    ∃ y, closure y ∧ x ≠ y ∧ Ancestor g.directed x y ∧
      Ancestor (WithinSpouse g closure) x y

private theorem maximum_on_finite_set (finite : Enumerated V) (rank : V → Nat)
    (eligible : V → Prop) (nonempty : ∃ v, eligible v) :
    ∃ top, eligible top ∧ ∀ v, eligible v → rank v ≤ rank top := by
  classical
  obtain ⟨entries, every⟩ := finite
  have maximize (entries : List V) (someEntry : ∃ v, v ∈ entries ∧ eligible v) :
      ∃ top, top ∈ entries ∧ eligible top ∧ ∀ v, v ∈ entries → eligible v → rank v ≤ rank top := by
    induction entries with
    | nil =>
      obtain ⟨_, invalid, _⟩ := someEntry
      exact (List.not_mem_nil invalid).elim
    | cons x rest ih =>
      by_cases later : ∃ v, v ∈ rest ∧ eligible v
      · obtain ⟨best, within, accepted, strongest⟩ := ih later
        by_cases headBetter : eligible x ∧ rank best < rank x
        · refine ⟨x, List.mem_cons_self, headBetter.1, ?_⟩
          intro v has candidate
          rcases List.mem_cons.mp has with eq | after
          · subst v
            exact Nat.le_refl _
          · exact Nat.le_trans (strongest v after candidate) (Nat.le_of_lt headBetter.2)
        · refine ⟨best, List.mem_cons_of_mem _ within, accepted, ?_⟩
          intro v has candidate
          rcases List.mem_cons.mp has with eq | after
          · subst v
            exact Nat.le_of_not_gt (fun high => headBetter ⟨candidate, high⟩)
          · exact strongest v after candidate
      · have headEligible : eligible x := by
          obtain ⟨v, present, good⟩ := someEntry
          rcases List.mem_cons.mp present with eq | after
          · subst v
            exact good
          · exact (later ⟨v, after, good⟩).elim
        refine ⟨x, List.mem_cons_self, headEligible, ?_⟩
        intro v present member
        rcases List.mem_cons.mp present with eq | after
        · subst v
          exact Nat.le_refl _
        · exact (later ⟨v, after, member⟩).elim
  obtain ⟨v, actual⟩ := nonempty
  obtain ⟨best, _, chosen, max⟩ := maximize entries ⟨v, every v, actual⟩
  exact ⟨best, chosen, fun u => max u (every u)⟩

theorem reachable_closure_is_ancestral_to_seed (finite : Enumerated V) {rank : V → Nat}
    (ranking : Ranking g rank) {seed closure : V → Prop}
    (closed : ClosedUnderUnfixedDistrict g seed closure) {x : V} (inside : closure x) :
    ∃ v, seed v ∧ Ancestor g.directed x v := by
  let eligible (v : V) := closure v ∧ Ancestor g.directed x v
  obtain ⟨last, ancestry, maximal⟩ := maximum_on_finite_set finite rank eligible ⟨x, inside, .refl x⟩
  refine ⟨last, ?_, ancestry.2⟩
  apply Classical.byContradiction
  intro notSeed
  obtain ⟨next, inClosure, off, ancestryNext, _⟩ := closed.nonfixable last ancestry.1 notSeed
  have before := strict_ancestor_lt ranking ancestryNext off
  exact Nat.not_le_of_gt before (maximal next ⟨inClosure, ancestor_trans ancestry.2 ancestryNext⟩)

theorem singleton_closure_is_spouse_connected_to_seed (finite : Enumerated V) {rank : V → Nat}
    (ranking : Ranking g rank) {seed x : V} {closure : V → Prop}
    (closed : ClosedUnderUnfixedDistrict g (fun x => x = seed) closure) (inside : closure x) :
    Ancestor (WithinSpouse g closure) x seed := by
  let eligible (v : V) := closure v ∧ Ancestor (WithinSpouse g closure) x v
  obtain ⟨last, ancestry, maximal⟩ := maximum_on_finite_set finite rank eligible ⟨x, inside, .refl x⟩
  have isSeed : last = seed := by
    apply Classical.byContradiction
    intro notSeed
    obtain ⟨next, inClosure, off, ancestryNext, paired⟩ := closed.nonfixable last ancestry.1 notSeed
    have before := strict_ancestor_lt ranking ancestryNext off
    exact Nat.not_le_of_gt before (maximal next ⟨inClosure, ancestor_trans ancestry.2 paired⟩)
  exact isSeed ▸ ancestry.2

private theorem spouse_reach_has_walk {closure ok : V → Prop} {x y : V}
    (spouseRoute : Ancestor (WithinSpouse g closure) x y) (allowed : ∀ x, closure x → ok x) :
    x = y ∨ ∃ inside, ColliderWalk g ok x true y true inside := by
  induction spouseRoute with
  | refl => exact .inl rfl
  | tail _ edge ih =>
    have marked := (show markedEdge g _ true _ true from .inr (.inr ⟨rfl,rfl,edge.2.2⟩))
    rcases ih with equal | ⟨earlier, walk⟩
    · exact .inr ⟨[], .single (equal.symm ▸ marked)⟩
    · exact .inr ⟨earlier ++ [_], walk.join rfl (allowed _ edge.1) (.single marked)⟩

/-- A parent of a vertex in the singleton closure supplies a projected
directed edge, with the connected closure giving the collider path. -/
theorem parent_of_singleton_closure_projects_directed (finite : Enumerated V) {rank : V → Nat}
    (ranking : Ranking g rank) {a b c : V} {closure : V → Prop}
    (closed : ClosedUnderUnfixedDistrict g (fun x => x = b) closure)
    (different : a ≠ b) (targetInClosure : closure c) (parent : g.directed a c) :
    projectedDirected g a b := by
  have reachesB (v : V) (inside : closure v) : Ancestor g.directed v b := by
    obtain ⟨found, form, reaches⟩ := reachable_closure_is_ancestral_to_seed finite ranking closed inside
    exact form ▸ reaches
  have paired := singleton_closure_is_spouse_connected_to_seed finite ranking closed targetInClosure
  let qualifies (v : V) := Ancestor g.directed v a ∨ Ancestor g.directed v b
  have all (x : V) (member : closure x) : qualifies x := .inr (reachesB x member)
  have first : markedEdge g a false c true := .inl ⟨rfl, rfl, parent⟩
  have ancestorAB : Ancestor g.directed a b := ancestor_trans (.tail (.refl a) parent) (reachesB c targetInClosure)
  refine ⟨?_, ancestorAB⟩
  rcases spouse_reach_has_walk paired all with atTarget | ⟨tail, route⟩
  · exact ⟨false, true, [], .single different (atTarget ▸ first)⟩
  · have opened : ColliderWalk g qualifies a false b true (c :: tail) :=
      .prepend first (all c targetInClosure) route
    obtain ⟨start, endMark, inside, path, _, _⟩ := simplify_collider_walk opened different
    exact ⟨start, endMark, inside, path⟩

/-- A spouse path through the two-vertex closure is an inducing path:
each interior vertex has an endpoint ancestor. -/
theorem spouse_connected_pair_closure_projects_adjacency (finite : Enumerated V) {rank : V → Nat}
    (ranking : Ranking g rank) {a b : V} {closure : V → Prop}
    (closed : ClosedUnderUnfixedDistrict g (fun x => x = a ∨ x = b) closure)
    (different : a ≠ b) (paired : Ancestor (WithinSpouse g closure) a b) : projectedAdj g a b := by
  have qualifies (v : V) (inside : closure v) : Ancestor g.directed v a ∨ Ancestor g.directed v b := by
    obtain ⟨stop, asSeed, ancestry⟩ := reachable_closure_is_ancestral_to_seed finite ranking closed inside
    exact asSeed.elim (fun eq => .inl (eq ▸ ancestry)) (fun eq => .inr (eq ▸ ancestry))
  obtain ⟨_, route⟩ := (spouse_reach_has_walk paired qualifies).resolve_left different
  obtain ⟨first, last, inside, path, _, _⟩ := simplify_collider_walk route different
  exact ⟨first, last, inside, path⟩

structure AridEdgeDescription (g arid : Diagram V) (closure : (V → Prop) → V → Prop) : Prop where
  reachable : ∀ seed, ClosedUnderUnfixedDistrict g seed (closure seed)
  directed : ∀ x y, arid.directed x y →
    x ≠ y ∧ ∃ parentTarget, closure (fun u => u = y) parentTarget ∧ g.directed x parentTarget
  spouse : ∀ x y, Spouses arid x y →
    x ≠ y ∧ Ancestor (WithinSpouse g (closure (fun u => u = x ∨ u = y))) x y

/-- The maximal arid graph and the MAG have the same marks when the
original diagram contains its projected MAG. No auxiliary stochastic
binary witness or nested-to-ordinary inclusion is needed. -/
theorem arid_projection_matches_contained_MAG
    (finite : Enumerated V) (acyclic : Acyclic g) (magical : BaseMAG mag)
    (projection : ProjectsTo g mag) (contains : Includes mag g)
    (aridProperties : AridCompletionReduction.AridGraphProperties g arid)
    {closure : (V → Prop) → V → Prop}
    (described : AridEdgeDescription g arid closure) :
    SameMarkedEdges arid mag := by
  obtain ⟨rank, ranked⟩ := finite_acyclic_has_ranking finite g acyclic
  have toMAG {x y : V} (edge : arid.directed x y) : mag.directed x y := by
    obtain ⟨different, node, inside, parent⟩ := described.directed x y edge
    exact (projection.directed x y).mp
      (parent_of_singleton_closure_projects_directed finite ranked (described.reachable _) different inside parent)
  have fromMAG {x y : V} (edge : mag.directed x y) : arid.directed x y :=
    aridProperties.keepsArrows (contains.1 edge)
  refine ⟨fun _ _ => ⟨toMAG, fromMAG⟩, ?_⟩
  intro x y
  constructor
  · intro pair
    obtain ⟨different, paired⟩ := described.spouse x y pair
    have inductiveAdj := spouse_connected_pair_closure_projects_adjacency finite ranked
      (described.reachable _) different paired
    rcases (projection.adjacency x y).mp inductiveAdj with direct | reverse | spouses
    · exact (aridProperties.noBow x y (fromMAG direct) pair).elim
    · exact (aridProperties.noBow y x (fromMAG reverse) (pair.elim Or.inr Or.inl)).elim
    · exact spouses
  · intro pair
    have old : GraphAdj g x y := .inr (.inr (pair.imp (fun e => contains.2 e) (fun e => contains.2 e)))
    rcases aridProperties.keepsAdjacency x y old with direct | reverse | spouses
    · exact ((magical.ancestral x y pair).1 (.tail (.refl _) (toMAG direct))).elim
    · exact ((magical.ancestral x y pair).2 (.tail (.refl _) (toMAG reverse))).elim
    · exact spouses

#print axioms parent_of_singleton_closure_projects_directed
#print axioms spouse_connected_pair_closure_projects_adjacency
#print axioms arid_projection_matches_contained_MAG

end CtfLean.AridInducingPaths
