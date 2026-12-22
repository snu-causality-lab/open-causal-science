import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.JointAdjustmentCandidates

namespace NPAdjustment.JointBoundaryPaths

open CtfLean.BowDownward CtfLean.MaximalProjectionCompletion CtfLean.MSeparation
open NPAdjustment.ConditionII NPAdjustment.HiddenTerminalCuts
open NPAdjustment.SetEndpointAugmentation NPAdjustment.JointOutcomeBoundary NPAdjustment.JointAdjustmentCandidates

variable {V : Type}

def outside (within causal sources : V → Prop) (v : V) : Prop :=
  within v ∧ ¬ causal v ∧ ¬ sources v

def colliders (g : Diagram V) (within causal sources : V → Prop) : V → Prop :=
  AncestralCollider g causal (outside within causal sources)

def parentCore (g : Diagram V) (sources : V → Prop) (target : V) (v : V) : Prop :=
  allowed g sources target v ∧ ParentsOf g (roots g sources target) v

def rungeColliders (g : Diagram V) (sources : V → Prop) (target : V) : V → Prop :=
  AncestralCollider (properBackdoor g sources target) (roots g sources target)
    (colliderUniverse g sources target)

/-- The boundary of the proper causal vertices in the augmented ancestor
graph is made of their parents, reachable bidirected colliders and parents
of those colliders. Treatment vertices are excluded by validity. -/
theorem boundary_inclusion {g : Diagram V} {sources selected : V → Prop} {target x : V}
    (irrefl : ∀ v, ¬ g.directed v v) (different : ¬ sources target)
    (targetRoot : roots g sources target target) (adjusts : valid g sources target selected)
    (member : boundary (properBackdoor g sources target)
      (closure (properBackdoor g sources target) sources target selected) (roots g sources target) x) :
    let h := properBackdoor g sources target
    let within := closure h sources target selected
    let cs := colliders h within (roots g sources target) sources
    parentCore g sources target x ∨ cs x ∨ ParentsOf h cs x := by
  let h := properBackdoor g sources target
  let causal := roots g sources target
  let within := closure h sources target selected
  let outer := outside within causal sources
  obtain ⟨xNotRoot, w, wRoot, wIn, xIn, i, o, ls, path⟩ := member
  have xNotSource : ¬ sources x := fun hx => treated_not_augmented_to_root irrefl different
    adjusts targetRoot hx wRoot (augment_symm ⟨wIn, xIn, i, o, ls, path⟩)
  have xOutside : outer x := ⟨xIn, xNotRoot, xNotSource⟩
  have xAllowed := closure_outside_roots_allowed irrefl different adjusts xIn xNotSource xNotRoot
  have trimmed : ∃ w', causal w' ∧ within w' ∧ ∃ i' internal,
      ColliderWalk h (fun v => within v ∧ ¬ causal v) w' i' x o internal := by
    rcases collider_last_root_suffix (roots := causal) (ColliderPath.walk path) with whole | existsTail
    · exact ⟨w, wRoot, wIn, i, ls, whole⟩
    · exact existsTail
  obtain ⟨w', wRoot', wIn', first, inner, walk⟩ := trimmed
  have noSource : ∀ a ∈ inner, ¬ sources a := by
    intro a member ha
    obtain ⟨near, initial⟩ := collider_prefix_at_inner walk member
    have relax := collider_walk_weaken initial (fun _ hv => hv.1)
    have ne : w' ≠ a := fun equal => root_outside_sources wRoot' (equal.symm ▸ ha)
    obtain ⟨i', o', between, simple, _, _⟩ := simplify_collider_walk relax ne
    have aIn : within a := ⟨a, .inl ha, .refl a⟩
    exact treated_not_augmented_to_root irrefl different adjusts targetRoot ha wRoot'
      (augment_symm ⟨wIn', aIn, i', o', between, simple⟩)
  have genuine : ColliderWalk h outer w' first x o inner :=
    collider_walk_refines walk (fun v member h => ⟨h.1, h.2, noSource v member⟩)
  have head : first = true := collider_departure_head genuine (by
    intro v either arrow
    have vOutside : outer v := either.elim id (fun same => same.symm ▸ xOutside)
    have vAllowed := closure_outside_roots_allowed irrefl different adjusts
      vOutside.1 vOutside.2.2 vOutside.2.1
    exact vAllowed (.inr ⟨w', wRoot', .tail (.refl w') arrow.1⟩))
  rw [head] at genuine
  cases o with
  | true =>
    exact .inr (.inl ⟨xOutside, w', wRoot',
      reverse_bidirected_collider_walk genuine (fun same => xNotRoot (same ▸ wRoot'))⟩)
  | false =>
    rcases collider_arrival_tail_parent genuine rfl with direct | ⟨c, cIn, arrow, _, subwalk⟩
    · exact .inl ⟨xAllowed, w', wRoot', direct.1⟩
    · have reversed := reverse_bidirected_collider_walk subwalk (fun same => cIn.2.1 (same ▸ wRoot'))
      exact .inr (.inr ⟨c, ⟨cIn, w', wRoot', reversed⟩, arrow⟩)

private theorem boundary_of_parentCore {g : Diagram V} {sources selected : V → Prop} {target x : V}
    (irrefl : ∀ v, ¬ g.directed v v) (parent : parentCore g sources target x) :
    let h := properBackdoor g sources target
    boundary h (closure h sources target selected) (roots g sources target) x := by
  let h := properBackdoor g sources target
  obtain ⟨permitted, w, root, arrow⟩ := parent
  have noSource : ¬ sources x := fun hx => source_outside_allowed hx permitted
  have noRoot : ¬ roots g sources target x := fun hx => root_outside_allowed hx permitted
  have hArrow : h.directed x w := ⟨arrow, fun removed => noSource removed.1⟩
  have wIn := closure_contains_roots (selected := selected) root
  have xIn := closure_ancestor_closed (.tail (.refl x) hArrow) wIn
  have distinct : w ≠ x := by
    intro equal
    subst w
    exact irrefl x arrow
  exact ⟨noRoot, w, root, wIn, xIn, true, false, [], .single distinct (.inr (.inl ⟨rfl, rfl, hArrow⟩))⟩

private theorem boundary_of_collider {g : Diagram V} {sources selected : V → Prop} {target x : V}
    (member : colliders (properBackdoor g sources target)
      (closure (properBackdoor g sources target) sources target selected) (roots g sources target) sources x) :
    let h := properBackdoor g sources target
    boundary h (closure h sources target selected) (roots g sources target) x := by
  obtain ⟨⟨xIn, xNotRoot, _⟩, w, root, inside, path⟩ := member
  exact ⟨xNotRoot, w, root, augment_symm ⟨xIn, closure_contains_roots root, true, true, inside,
    collider_weaken path (fun _ h => h.1)⟩⟩

private theorem boundary_of_collider_parent {g : Diagram V} {sources selected : V → Prop} {target x : V}
    (irrefl : ∀ v, ¬ g.directed v v) (different : ¬ sources target)
    (adjusts : valid g sources target selected)
    (parent : ParentsOf (properBackdoor g sources target)
      (colliders (properBackdoor g sources target)
        (closure (properBackdoor g sources target) sources target selected) (roots g sources target) sources) x) :
    let h := properBackdoor g sources target
    boundary h (closure h sources target selected) (roots g sources target) x := by
  let h := properBackdoor g sources target
  obtain ⟨c, ⟨⟨cIn, cNotRoot, cNotSource⟩, w, wRoot, _, path⟩, arrow⟩ := parent
  have cAllowed := closure_outside_roots_allowed irrefl different adjusts cIn cNotSource cNotRoot
  have xNotRoot : ¬ roots g sources target x := fun root => cAllowed (.inr ⟨x, root, .tail (.refl x) arrow.1⟩)
  have xIn := closure_ancestor_closed (.tail (.refl x) arrow) cIn
  have pathWalk := ColliderPath.walk (collider_weaken path (fun _ h => h.1))
  have joined : ColliderWalk h (closure h sources target selected) x false w true _ :=
    .prepend (.inl ⟨rfl, rfl, arrow⟩) cIn pathWalk
  have distinct : x ≠ w := fun same => xNotRoot (same.symm ▸ wRoot)
  obtain ⟨i, o, inside, simple, _, _⟩ := simplify_collider_walk joined distinct
  exact ⟨xNotRoot, w, wRoot, augment_symm ⟨xIn, closure_contains_roots wRoot, i, o, inside, simple⟩⟩

theorem boundary_iff_parent_or_collider {g : Diagram V} {sources selected : V → Prop} {target x : V}
    (irrefl : ∀ v, ¬ g.directed v v) (different : ¬ sources target)
    (targetRoot : roots g sources target target) (adjusts : valid g sources target selected) :
    let h := properBackdoor g sources target
    let within := closure h sources target selected
    let cs := colliders h within (roots g sources target) sources
    boundary h within (roots g sources target) x ↔
      parentCore g sources target x ∨ cs x ∨ ParentsOf h cs x := by
  constructor
  · exact boundary_inclusion irrefl different targetRoot adjusts
  · rintro (parent | collider | colliderParent)
    · exact boundary_of_parentCore irrefl parent
    · exact boundary_of_collider collider
    · exact boundary_of_collider_parent irrefl different adjusts colliderParent

private theorem runge_outside_iff {g : Diagram V} {sources selected : V → Prop} {target : V}
    (irrefl : ∀ v, ¬ g.directed v v) (different : ¬ sources target)
    (targetRoot : roots g sources target target) (adjusts : valid g sources target selected) (x : V) :
    outside (closure (properBackdoor g sources target) sources target (colliderUniverse g sources target))
      (roots g sources target) sources x ↔ colliderUniverse g sources target x := by
  constructor
  · rintro ⟨within, noRoot, noSource⟩
    rcases (universe_closure_iff irrefl different targetRoot adjusts x).mp within with hs | hr | member
    · exact (noSource hs).elim
    · exact (noRoot hr).elim
    · exact member
  · intro member
    exact ⟨(universe_closure_iff irrefl different targetRoot adjusts x).mpr (.inr (.inr member)),
      fun root => root_outside_allowed root member.1,
      fun hs => source_outside_allowed hs member.1⟩

theorem runge_iff_parent_or_collider {g : Diagram V} {sources selected : V → Prop} {target x : V}
    (irrefl : ∀ v, ¬ g.directed v v) (different : ¬ sources target)
    (targetRoot : roots g sources target target) (adjusts : valid g sources target selected) :
    runge g sources target x ↔ parentCore g sources target x ∨ rungeColliders g sources target x ∨
      ParentsOf (properBackdoor g sources target) (rungeColliders g sources target) x := by
  have eqOut : outside (closure (properBackdoor g sources target) sources target
      (colliderUniverse g sources target)) (roots g sources target) sources =
      colliderUniverse g sources target := by
    funext v
    exact propext (runge_outside_iff irrefl different targetRoot adjusts v)
  have repr := boundary_iff_parent_or_collider (x := x) irrefl different targetRoot
    (collider_universe_valid different targetRoot adjusts)
  change runge g sources target x ↔ _ at repr
  unfold colliders at repr
  rw [eqOut] at repr
  exact repr

end NPAdjustment.JointBoundaryPaths

#print axioms NPAdjustment.JointBoundaryPaths.boundary_iff_parent_or_collider
#print axioms NPAdjustment.JointBoundaryPaths.runge_iff_parent_or_collider
