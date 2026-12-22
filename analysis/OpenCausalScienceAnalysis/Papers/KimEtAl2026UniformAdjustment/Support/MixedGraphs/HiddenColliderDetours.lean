import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.MixedGraphs.MActiveWalks
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.MixedGraphs.HiddenElimination

/-!
# Removing hidden colliders from an active full-DAG walk

A hidden collider on an observed-condition active path has an observed
descendant on a directed route to the conditioning set. Redirect the walk
along that route until its first observed vertex and back. The observed
turn is open; both visits to the original collider and all other hidden
turns on the inserted directed arms are noncolliders. This preserves
m-activity and the original endpoint marks.
-/

namespace CtfLean.HiddenColliderDetours

open BowDownward WorldTerms HiddenElimination MSeparation MActiveWalks

variable {Node : Type} {graph : Graph Node} {visible condition : Node → Prop}

def dagDiagram (graph : Graph Node) : Diagram Node :=
  ⟨graph.parent, fun _ _ => False⟩

def LatentNoncolliderAt (graph : Graph Node) (visible condition : Node → Prop)
    (node : Node) (i o : Bool) : Prop :=
  ActiveAt (dagDiagram graph) condition node i o ∧ (i = true ∧ o = true → visible node)

private theorem hidden_route_append {x y z : Node} (first : HiddenRoute graph visible x y)
    (hidden : ¬ visible y) (step : graph.parent y z) : HiddenRoute graph visible x z := by
  induction first with
  | here => exact .prepend step hidden (.here _)
  | prepend edge notSeen _ ih => exact .prepend edge notSeen (ih hidden step)

private theorem ancestor_or_visible_stop {x y : Node} (path : Ancestor graph.parent x y) :
    HiddenRoute graph visible x y ∨ ∃ stop, visible stop ∧
      HiddenRoute graph visible x stop ∧ Ancestor graph.parent stop y := by
  induction path with
  | refl => exact Or.inl (.here _)
  | @tail last target _ next ih =>
    rcases ih with onlyHidden | ⟨stop, observed, begins, ends⟩
    · by_cases seen : visible last
      · exact Or.inr ⟨last, seen, onlyHidden, .tail (.refl _) next⟩
      · exact Or.inl (hidden_route_append onlyHidden seen next)
    · exact Or.inr ⟨stop, observed, begins, .tail ends next⟩

/-- Any directed route to an observed variable has a first observed stop,
with only hidden nodes before it. -/
theorem first_visible_on_ancestry {x endpoint : Node} (seen : visible endpoint)
    (path : Ancestor graph.parent x endpoint) :
    ∃ stop, visible stop ∧ HiddenRoute graph visible x stop ∧ Ancestor graph.parent stop endpoint := by
  rcases (ancestor_or_visible_stop (visible := visible) path) with hidden | first
  · exact ⟨endpoint, seen, hidden, .refl _⟩
  · exact first

private theorem visible_route_start {x y : Node} (path : HiddenRoute graph visible x y)
    (seen : visible x) : x = y := by
  cases path with
  | here => rfl
  | prepend _ hidden _ => exact (hidden seen).elim

private theorem ordinary_arrow {x y : Node} (edge : graph.parent x y) :
    markedEdge (dagDiagram graph) x false y true :=
  .inl ⟨rfl, rfl, edge⟩

private theorem unconditioned_turn {node : Node} {i o : Bool} (outside : ¬ condition node)
    (noTwoHeads : ¬ (i = true ∧ o = true)) :
    LatentNoncolliderAt graph visible condition node i o :=
  ⟨⟨fun two => (noTwoHeads two).elim, fun _ => outside⟩, fun two => (noTwoHeads two).elim⟩

private theorem hidden_route_active_arm (supported : ∀ x, condition x → visible x)
    {x y : Node} (different : x ≠ y) (route : HiddenRoute graph visible x y) :
    ∃ inside, MixedWalk (dagDiagram graph) (LatentNoncolliderAt graph visible condition)
      x false y true inside := by
  induction route with
  | here => exact (different rfl).elim
  | @prepend x next y edge _ rest ih =>
    by_cases atEnd : next = y
    · subst next
      exact ⟨[], .edge (ordinary_arrow edge)⟩
    · have notVisible : ¬ visible next := fun seen => atEnd (visible_route_start rest seen)
      obtain ⟨later, path⟩ := ih atEnd
      have out : ¬ condition next := fun incl => notVisible (supported next incl)
      have noBoth : ¬ (true = true ∧ false = true) := fun marks => Bool.noConfusion marks.2
      exact ⟨next :: later, .prepend (ordinary_arrow edge)
        (unconditioned_turn out noBoth) path⟩

private theorem reverse_repaired {x y : Node} {a b : Bool} {inside : List Node}
    (path : MixedWalk (dagDiagram graph) (LatentNoncolliderAt graph visible condition)
      x a y b inside) :
    MixedWalk (dagDiagram graph) (LatentNoncolliderAt graph visible condition)
      y b x a inside.reverse := by
  apply path.reverse.mapInterior
  intro v _ i o turn
  exact ⟨⟨fun two => turn.1.1 ⟨two.2, two.1⟩,
    fun notBoth => turn.1.2 (fun two => notBoth ⟨two.2, two.1⟩)⟩,
    fun two => turn.2 ⟨two.2, two.1⟩⟩

/-- Replace each active hidden collider by an observed, still active turn.
The resulting active walk has no hidden colliders. -/
theorem remove_hidden_colliders (supported : ∀ x, condition x → visible x)
    {x y : Node} {a b : Bool} {inside : List Node}
    (path : MixedWalk (dagDiagram graph) (ActiveAt (dagDiagram graph) condition) x a y b inside) :
    ∃ repaired, MixedWalk (dagDiagram graph) (LatentNoncolliderAt graph visible condition)
      x a y b repaired := by
  induction path with
  | edge step =>
    exact ⟨[], .edge step⟩
  | @prepend x collider finish a i o b inside first turn suffix ih =>
    obtain ⟨rest, transformed⟩ := ih
    classical
    by_cases seen : visible collider
    · exact ⟨collider :: rest, .prepend first ⟨turn, fun _ => seen⟩ transformed⟩
    by_cases actual : i = true ∧ o = true
    · obtain ⟨rfl, rfl⟩ := actual
      obtain ⟨conditioning, conditioned, toCondition⟩ := turn.1 ⟨rfl, rfl⟩
      obtain ⟨stop, atObserved, outward, onward⟩ :=
        first_visible_on_ancestry (graph := graph) (supported conditioning conditioned) toCondition
      have distinct : collider ≠ stop := fun equal => seen (equal.symm ▸ atObserved)
      obtain ⟨arm, going⟩ := hidden_route_active_arm supported distinct outward
      have openAtStop : LatentNoncolliderAt graph visible condition stop true true :=
        ⟨⟨fun _ => ⟨conditioning, conditioned, onward⟩, fun contr => (contr ⟨rfl, rfl⟩).elim⟩,
          fun _ => atObserved⟩
      have back := reverse_repaired going
      have roundTrip := going.join openAtStop back
      have outside : ¬ condition collider := fun mem => seen (supported collider mem)
      have leftTurn : LatentNoncolliderAt graph visible condition collider true false :=
        unconditioned_turn outside (fun marks => Bool.noConfusion marks.2)
      have rightTurn : LatentNoncolliderAt graph visible condition collider false true :=
        unconditioned_turn outside (fun marks => Bool.noConfusion marks.1)
      have extended := MixedWalk.join (.edge first) leftTurn roundTrip
      exact ⟨_, extended.join rightTurn transformed⟩
    · exact ⟨collider :: rest, .prepend first ⟨turn, fun both => (actual both).elim⟩ transformed⟩

/-- The repair applies to every active path between observed vertices and
gives a witness suitable for projecting latent noncollider stretches. -/
theorem observed_connection_gives_repaired_walk (supported : ∀ x, condition x → visible x)
    {x y : Node} (connected : MConnected (dagDiagram graph) condition x y) :
    ∃ a b inside, MixedWalk (dagDiagram graph) (LatentNoncolliderAt graph visible condition)
      x a y b inside := by
  obtain ⟨a, b, _, walk, _⟩ := connected
  obtain ⟨inside, repaired⟩ := remove_hidden_colliders supported walk
  exact ⟨a, b, inside, repaired⟩

#print axioms first_visible_on_ancestry
#print axioms remove_hidden_colliders
#print axioms observed_connection_gives_repaired_walk

end CtfLean.HiddenColliderDetours
