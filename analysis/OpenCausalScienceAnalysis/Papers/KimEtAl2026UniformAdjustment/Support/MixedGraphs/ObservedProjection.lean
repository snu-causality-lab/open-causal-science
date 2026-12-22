import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.MixedGraphs.HiddenElimination
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.MixedGraphs.LatentProjection

/-!
# Observed latent-projection ancestry and inactive arrows

The ordinary projection has a directed edge for a directed path with latent
internal vertices and a bidirected edge for a simple latent-only trek.
This module keeps it separate from maximal ancestral projection. In
particular, when an observed arrow is added to the full DAG, the ordinary
projection gains exactly that arrow and retains its old bidirected edges.
-/

namespace CtfLean.ObservedProjection

open WorldTerms HiddenElimination BowDownward LatentProjection

universe v s

variable {Full Root : Type} {Value : Full → Type v} {RootValue : Root → Type s}
variable {graph : Graph Full}

private theorem ancestry_mono {Node : Type} {left right : Rel Node}
    (includes : Subrel left right) {x y : Node} (path : Ancestor left x y) :
    Ancestor right x y := by
  induction path with
  | refl => exact .refl _
  | tail _ edge ih => exact .tail ih (includes edge)

private theorem ancestry_trans {Node : Type} {edge : Rel Node} {x y z : Node}
    (first : Ancestor edge x y) (last : Ancestor edge y z) : Ancestor edge x z := by
  induction last with
  | refl => exact first
  | tail _ edge ih => exact .tail ih edge

private theorem edge_before_ancestor {Node : Type} {edge : Rel Node} {x y z : Node}
    (step : edge x y) (rest : Ancestor edge y z) : Ancestor edge x z :=
  ancestry_trans (.tail (.refl x) step) rest

private theorem route_append {visible : Full → Prop} {p y z : Full}
    (suffix : HiddenRoute graph visible p y) (hidden : ¬ visible y) (step : graph.parent y z) :
    HiddenRoute graph visible p z := by
  induction suffix with
  | here y => exact .prepend step hidden (.here z)
  | prepend edge notSeen _ ih => exact .prepend edge notSeen (ih hidden step)

private theorem route_is_ancestral {visible : Full → Prop} {p x : Full}
    (path : HiddenRoute graph visible p x) : Ancestor graph.parent p x := by
  induction path with
  | here x => exact .refl x
  | prepend edge _ _ ih => exact edge_before_ancestor edge ih

/-- A nonempty directed path whose internal vertices are all hidden. -/
def ThroughHidden (graph : Graph Full) (visible : Full → Prop) (p x : Full) : Prop :=
  ∃ cursor, HiddenRoute graph visible cursor x ∧ graph.parent p cursor

private theorem observed_parent_full_anc {visible : Full → Prop} {p x : Observed visible}
    (edge : ObservedParent graph visible p x) : Ancestor graph.parent p.val x.val := by
  obtain ⟨_, suffix, first⟩ := edge
  exact edge_before_ancestor first (route_is_ancestral suffix)

private theorem projected_ancestry_to_full {visible : Full → Prop} {p x : Observed visible}
    (path : Ancestor (ObservedParent graph visible) p x) : Ancestor graph.parent p.val x.val := by
  induction path with
  | refl => exact .refl _
  | tail _ edge ih => exact ancestry_trans ih (observed_parent_full_anc edge)

private theorem full_ancestry_split {visible : Full → Prop} (start : Observed visible) {x : Full}
    (path : Ancestor graph.parent start.val x) :
    ∃ stop : Observed visible, Ancestor (ObservedParent graph visible) start stop ∧
      (stop.val = x ∨ (¬ visible x ∧ ThroughHidden graph visible stop.val x)) := by
  induction path with
  | refl => exact ⟨start, .refl start, Or.inl rfl⟩
  | @tail y z _ next ih =>
    obtain ⟨stop, first, atStop | ⟨lastHidden, bridge⟩⟩ := ih
    · subst y
      by_cases seen : visible z
      · exact ⟨⟨z, seen⟩, .tail first ⟨z, .here z, next⟩, Or.inl rfl⟩
      · exact ⟨stop, first, Or.inr ⟨seen, z, .here z, next⟩⟩
    · obtain ⟨cursor, suffix, edge⟩ := bridge
      have allHidden := route_append suffix lastHidden next
      by_cases seen : visible z
      · exact ⟨⟨z, seen⟩, .tail first ⟨cursor, allHidden, edge⟩, Or.inl rfl⟩
      · exact ⟨stop, first, Or.inr ⟨seen, cursor, allHidden, edge⟩⟩

/-- Paths through original hidden nodes can be compressed at consecutive
observed encounters. Directed ancestry on the observed variables is exact. -/
theorem observed_ancestry_iff_full (visible : Full → Prop) (s t : Observed visible) :
    Ancestor (ObservedParent graph visible) s t ↔ Ancestor graph.parent s.val t.val := by
  constructor
  · exact projected_ancestry_to_full
  · intro path
    obtain ⟨stop, first, hStop | hHidden⟩ := full_ancestry_split s path
    · have same : stop = t := Subtype.ext hStop
      exact same ▸ first
    · exact (hHidden.1 t.property).elim

private theorem promoted_endogenous_ancestral (scm : RootSCM Value RootValue graph)
    {x y : Full} (path : Ancestor graph.parent x y) :
    Ancestor (promotedGraph scm).parent (.inl x) (.inl y) := by
  induction path with
  | refl => exact .refl _
  | @tail a b _ edge ih =>
    exact .tail ih (show (promotedGraph scm).parent (.inl a) (.inl b) from edge)

private theorem promoted_ancestral_from_endogenous (scm : RootSCM Value RootValue graph)
    (x : Full) {target : Sum Full Root}
    (path : Ancestor (promotedGraph scm).parent (.inl x) target) :
    ∃ y, target = .inl y ∧ Ancestor graph.parent x y := by
  induction path with
  | refl => exact ⟨x, rfl, .refl x⟩
  | @tail a b _ edge ih =>
    obtain ⟨y, equal, original⟩ := ih
    subst a
    cases b with
    | inl z => exact ⟨z, rfl, .tail original edge⟩
    | inr _ => exact edge.elim

/-- The promoted-root DAG has exactly the directed ancestry of the ordinary
latent projection, when endpoints are observed. -/
theorem observed_ancestry_iff_promoted (scm : RootSCM Value RootValue graph)
    (visible : Full → Prop) (s t : Observed visible) :
    Ancestor (ObservedParent graph visible) s t ↔
      Ancestor (promotedGraph scm).parent (.inl s.val) (.inl t.val) := by
  rw [observed_ancestry_iff_full]
  constructor
  · exact promoted_endogenous_ancestral scm
  · intro path
    obtain ⟨target, equal, original⟩ := promoted_ancestral_from_endogenous scm s.val path
    exact (Sum.inl.inj equal).symm ▸ original

def ordinaryProjection (scm : RootSCM Value RootValue graph) (visible : Full → Prop) :
    Diagram (Observed visible) :=
  ⟨ObservedParent graph visible, SimpleHiddenFork scm visible⟩

/-- Pairwise distinct members of a primitive root's observed scope form an
edge of the ordinary bidirected projection. -/
theorem projected_root_scope_clique (scm : RootSCM Value RootValue graph)
    (visible : Full → Prop) (root : Root) {x y : Observed visible}
    (distinct : x ≠ y) (first : ProjectedRoot scm visible root x)
    (last : ProjectedRoot scm visible root y) :
    (ordinaryProjection scm visible).bidirected x y :=
  shared_root_gives_simple_fork scm visible root distinct first last

private theorem hidden_route_visible_start {Node : Type} {g : Graph Node} {visible : Node → Prop}
    {x y : Node} (path : HiddenRoute g visible x y) (observed : visible x) : x = y := by
  cases path with
  | here => rfl
  | prepend _ hidden _ => exact (hidden observed).elim

/-- The added edge cannot occur in a hidden suffix. -/
theorem hidden_route_invariant_under_observed_edge {Node : Type} {old new : Graph Node}
    (visible : Node → Prop) {a b : Node} (seenA : visible a)
    (edges : ∀ x y, new.parent x y ↔ old.parent x y ∨ (x = a ∧ y = b))
    (s t : Node) :
    HiddenRoute new visible s t ↔ HiddenRoute old visible s t := by
  constructor
  · intro route
    induction route with
    | here => exact .here _
    | prepend edge hidden _ ih =>
      rcases (edges _ _).mp edge with prior | ⟨same, _⟩
      · exact .prepend prior hidden ih
      · exact (hidden (same.symm ▸ seenA)).elim
  · intro route
    induction route with
    | here => exact .here _
    | prepend edge hidden _ ih =>
      exact .prepend ((edges _ _).mpr (Or.inl edge)) hidden ih

/-- If an added observed arrow is used in a projected directed edge, it has
to supply that edge's two endpoints. -/
theorem observed_parent_invariant_under_observed_edge {Node : Type} {old new : Graph Node}
    (visible : Node → Prop) (a b : Observed visible)
    (edges : ∀ x y, new.parent x y ↔ old.parent x y ∨ (x = a.val ∧ y = b.val))
    (s t : Observed visible) :
    ObservedParent new visible s t ↔ ObservedParent old visible s t ∨ (s = a ∧ t = b) := by
  constructor
  · rintro ⟨cursor, route, edge⟩
    have oldRoute := (hidden_route_invariant_under_observed_edge visible a.property edges
      cursor t.val).mp route
    rcases (edges s.val cursor).mp edge with prior | ⟨first, last⟩
    · exact Or.inl ⟨cursor, oldRoute, prior⟩
    · have ends := hidden_route_visible_start oldRoute (last.symm ▸ b.property)
      exact Or.inr ⟨Subtype.ext first, Subtype.ext (ends.symm.trans last)⟩
  · rintro (⟨cursor, route, edge⟩ | ⟨first, last⟩)
    · exact ⟨cursor, (hidden_route_invariant_under_observed_edge visible a.property edges
        cursor t.val).mpr route, (edges s.val cursor).mpr (Or.inl edge)⟩
    · subst s
      subst t
      exact ⟨b.val, .here _, (edges a.val b.val).mpr (Or.inr ⟨rfl, rfl⟩)⟩

/-- The explicit simple hidden arms are unchanged, including their vertex
lists. Thus their disjointness and their retained marks do not change. -/
theorem hidden_arm_invariant_under_observed_edge {Node : Type} {old new : Graph Node}
    (visible : Node → Prop) {a b : Node} (seenA : visible a)
    (edges : ∀ x y, new.parent x y ↔ old.parent x y ∨ (x = a ∧ y = b))
    (s t : Node) (arm : List Node) :
    HiddenArm new visible s t arm ↔ HiddenArm old visible s t arm := by
  constructor
  · intro route
    induction route with
    | here => exact .here _
    | prepend edge hidden _ ih =>
      rcases (edges _ _).mp edge with prior | ⟨same, _⟩
      · exact .prepend prior hidden ih
      · exact (hidden (same.symm ▸ seenA)).elim
  · intro route
    induction route with
    | here => exact .here _
    | prepend edge hidden _ ih =>
      exact .prepend ((edges _ _).mpr (Or.inl edge)) hidden ih

private noncomputable def newRank (graph : Graph Full) (a : Full) (x : Full) : Nat :=
  open scoped Classical in
  if Ancestor graph.parent x a then graph.rank x else graph.rank x + (graph.rank a + 1)

private theorem new_rank_existing (graph : Graph Full) (a : Full) {x y : Full}
    (edge : graph.parent x y) : newRank graph a x < newRank graph a y := by
  classical
  have original := graph.parentBefore edge
  by_cases fromX : Ancestor graph.parent x a
  · by_cases fromY : Ancestor graph.parent y a
    · simpa only [newRank, ite_eq_left fromX, ite_eq_left fromY] using original
    · simp only [newRank, ite_eq_left fromX, ite_eq_right fromY]
      exact Nat.lt_of_lt_of_le original (Nat.le_add_right _ _)
  · have notFromY : ¬ Ancestor graph.parent y a :=
      fun path => fromX (edge_before_ancestor edge path)
    simpa only [newRank, ite_eq_right fromX, ite_eq_right notFromY] using
      Nat.add_lt_add_right original (graph.rank a + 1)

private theorem new_rank_added (graph : Graph Full) (a b : Full)
    (noReverse : ¬ Ancestor graph.parent b a) : newRank graph a a < newRank graph a b := by
  simp only [newRank, ite_eq_left (Ancestor.refl a), ite_eq_right noReverse]
  omega

/-- The added edge admits a topological rank even if the old rank happened to
order its endpoints in the opposite way. Move nonancestors of its source
after all ancestors of the source. -/
noncomputable def addArrow (graph : Graph Full) (a b : Full)
    (noReverse : ¬ Ancestor graph.parent b a) : Graph Full where
  parent x y := graph.parent x y ∨ (x = a ∧ y = b)
  rank := newRank graph a
  parentBefore := by
    intro x y possible
    rcases possible with prior | ⟨first, last⟩
    · exact new_rank_existing graph a prior
    · subst x
      subst y
      exact new_rank_added graph a b noReverse

/-- Directed ancestry after adding one acyclic arrow has the exact old path
or one path through that arrow. -/
theorem added_ancestor_iff (graph : Graph Full) (a b : Full)
    (noReverse : ¬ Ancestor graph.parent b a) (s t : Full) :
    Ancestor (addArrow graph a b noReverse).parent s t ↔
      Ancestor graph.parent s t ∨ (Ancestor graph.parent s a ∧ Ancestor graph.parent b t) := by
  constructor
  · intro path
    induction path with
    | refl => exact Or.inl (.refl _)
    | tail _ edge ih =>
      rcases edge with oldEdge | ⟨rfl, rfl⟩
      · exact ih.elim (fun oldPath => Or.inl (.tail oldPath oldEdge))
          (fun ⟨toStart, fromFinish⟩ => Or.inr ⟨toStart, .tail fromFinish oldEdge⟩)
      · exact ih.elim (fun oldPath => Or.inr ⟨oldPath, .refl _⟩)
          (fun ⟨_, returns⟩ => (noReverse returns).elim)
  · intro desc
    have keep {x y : Full} (path : Ancestor graph.parent x y) :
        Ancestor (addArrow graph a b noReverse).parent x y :=
      ancestry_mono (fun _ _ edge => Or.inl edge) path
    rcases desc with old | ⟨first, last⟩
    · exact keep old
    · exact ancestry_trans (.tail (keep first) (Or.inr ⟨rfl, rfl⟩)) (keep last)

/-- Use the original equation and ignore the added parent slot. -/
def withInactiveArrow (scm : RootSCM Value RootValue graph) (a b : Full)
    (noReverse : ¬ Ancestor graph.parent b a) :
    RootSCM Value RootValue (addArrow graph a b noReverse) where
  scope := scm.scope
  mechanism x roots parents := scm.mechanism x roots (fun p edge => parents p (Or.inl edge))

/-- The equation extension preserves the full response under all hard
interventions, so in particular under every intervention on observed nodes. -/
theorem inactive_arrow_preserves_hard (scm : RootSCM Value RootValue graph) (a b : Full)
    (noReverse : ¬ Ancestor graph.parent b a)
    (state : RootState RootValue) (hard : HardIntervention Value) (x : Full) :
    runHard (withInactiveArrow scm a b noReverse).toModel state hard x =
      runHard scm.toModel state hard x := by
  let augmented := (withInactiveArrow scm a b noReverse).toModel
  change runHard augmented state hard x = runHard scm.toModel state hard x
  refine (InvImage.wf graph.rank Nat.lt_wfRel.wf).induction
    (C := fun y => runHard augmented state hard y = runHard scm.toModel state hard y) x ?_
  intro current ih
  rw [runHard.eq_def augmented state hard current, runHard.eq_def scm.toModel state hard current]
  cases hard current
  · change scm.mechanism current (fun root => state root.val)
      (fun p _ => runHard augmented state hard p) =
        scm.mechanism current (fun root => state root.val) (fun p _ => runHard scm.toModel state hard p)
    apply congrArg (scm.mechanism current (fun root => state root.val))
    funext p edge
    exact ih p (graph.parentBefore edge)
  · rfl

private theorem promoted_parents_with_arrow (scm : RootSCM Value RootValue graph) (a b : Full)
    (noReverse : ¬ Ancestor graph.parent b a) (x y : Sum Full Root) :
    (promotedGraph (withInactiveArrow scm a b noReverse)).parent x y ↔
      (promotedGraph scm).parent x y ∨ (x = .inl a ∧ y = .inl b) := by
  cases x <;> cases y <;> simp [promotedGraph, withInactiveArrow, addArrow]

/-- The ordinary latent projection gains exactly the added directed edge.
Every bidirected trek between observed nodes has the same witness as before. -/
theorem inactive_observed_arrow_projection (scm : RootSCM Value RootValue graph)
    (visible : Full → Prop) (a b : Observed visible)
    (noReverse : ¬ Ancestor graph.parent b.val a.val) (s t : Observed visible) :
    let before := ordinaryProjection scm visible
    let after := ordinaryProjection (withInactiveArrow scm a.val b.val noReverse) visible
    (after.directed s t ↔ before.directed s t ∨ (s = a ∧ t = b)) ∧
    (after.bidirected s t ↔ before.bidirected s t) := by
  constructor
  · exact observed_parent_invariant_under_observed_edge visible a b (fun _ _ => Iff.rfl) s t
  · let seen := promotedVisible (Root := Root) visible
    let new := promotedGraph (withInactiveArrow scm a.val b.val noReverse)
    let old := promotedGraph scm
    have stable (x y : Sum Full Root) (arm : List (Sum Full Root)) :
        HiddenArm new seen x y arm ↔ HiddenArm old seen x y arm :=
      hidden_arm_invariant_under_observed_edge seen (a := .inl a.val) (b := .inl b.val)
        a.property (promoted_parents_with_arrow scm a.val b.val noReverse) x y arm
    constructor
    · rintro ⟨distinct, common, l, r, hidden, left, right, separated⟩
      exact ⟨distinct, common, l, r, hidden,
        (stable common (.inl s.val) l).mp left, (stable common (.inl t.val) r).mp right, separated⟩
    · rintro ⟨distinct, common, l, r, hidden, left, right, separated⟩
      exact ⟨distinct, common, l, r, hidden,
        (stable common (.inl s.val) l).mpr left, (stable common (.inl t.val) r).mpr right, separated⟩

/-- Nested observed worlds and conjunctions inherit inactive-arrow equality. -/
theorem inactive_observed_arrow_preserves_event (scm : RootSCM Value RootValue graph)
    (visible : Full → Prop) (a b : Observed visible)
    (noReverse : ¬ Ancestor graph.parent b.val a.val)
    (state : RootState RootValue) {n : Nat} (plan : WorldPlan (ObservedValue Value visible) n)
    (atoms : List (WorldAtom (ObservedValue Value visible) n)) :
    worldEventHolds (runWorld (evalFullObservedHard
      (withInactiveArrow scm a.val b.val noReverse) visible state) plan) atoms ↔
      worldEventHolds (runWorld (evalFullObservedHard scm visible state) plan) atoms :=
  hard_response_agreement_implies_event_agreement _ _ (fun hard x =>
    inactive_arrow_preserves_hard scm a.val b.val noReverse state (liftHard visible hard) x.val)
    plan atoms

#print axioms observed_ancestry_iff_full
#print axioms observed_ancestry_iff_promoted
#print axioms added_ancestor_iff
#print axioms inactive_arrow_preserves_hard
#print axioms inactive_observed_arrow_projection
#print axioms inactive_observed_arrow_preserves_event

end CtfLean.ObservedProjection
