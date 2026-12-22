import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.ConditionIICore

/-!
# Ancestral Runge attachments and the ancestral SSR boundary

This proves the path equivalence behind the ancestral step of Condition II.
It uses the already identified SSR boundary P0 ∪ C_K ∪ pa(C_K). Every
interior vertex of an ancestral bidirected path has its own suffix to the
causal roots, so it belongs to C_K and consequently to the global collider
set C. This makes the eligibility condition on the attachment explicit.
-/

namespace NPAdjustment.ConditionII

open CtfLean.BowDownward CtfLean.MaximalProjectionCompletion

variable {V : Type} {g : Diagram V}

def AncestralCollider (g : Diagram V) (roots allowedAnc : V → Prop) (v : V) : Prop :=
  allowedAnc v ∧ ∃ w, roots w ∧ ∃ inside, ColliderPath g allowedAnc v true w true inside

def ParentsOf (g : Diagram V) (set : V → Prop) (v : V) : Prop :=
  ∃ child, set child ∧ g.directed v child

def CollidersAndParents (g : Diagram V) (roots allowedAnc : V → Prop) (v : V) : Prop :=
  AncestralCollider g roots allowedAnc v ∨
  ParentsOf g (AncestralCollider g roots allowedAnc) v

/-- Every ancestral internal vertex can use its remaining bidirected suffix
to show that it is itself an ancestral collider included in C_K. -/
theorem collider_walk_with_global_interiors {roots allowedAnc globalC : V → Prop}
    (allIncluded : ∀ v, AncestralCollider g roots allowedAnc v → globalC v)
    {s w : V} {i o : Bool} {inside : List V}
    (path : ColliderPath g allowedAnc s i w o inside) (root : roots w) (head : o = true) :
    ColliderWalk g (fun v => globalC v ∧ allowedAnc v) s i w o inside := by
  induction path with
  | single _ edge => exact .single edge
  | prepend _ _ _ edge mid suffix ih =>
      exact .prepend edge ⟨allIncluded _ ⟨mid, _, root, _, head ▸ suffix⟩, mid⟩ (ih root head)

/-- A Runge attachment of an allowed ancestral source yields membership
in the collider/parent part of the ancestral boundary. A source of a
directed first edge uses the first internal collider as its child. -/
theorem ancestral_attachment_is_collider_or_parent {roots allowedAnc globalC : V → Prop}
    {o : V} (sourceAllowed : allowedAnc o)
    (attached : Attached g roots (fun v => globalC v ∧ allowedAnc v) o) :
    CollidersAndParents g roots allowedAnc o := by
  obtain ⟨w, root, first, inside, path, direct⟩ := attached
  cases first with
  | true =>
      exact .inl ⟨sourceAllowed, w, root, inside, collider_weaken path (fun _ h => h.2)⟩
  | false =>
      cases path with
      | single _ _ => cases direct rfl
      | prepend _ _ _ edge middle suffix =>
          exact .inr ⟨_, ⟨middle.2, w, root, _, collider_weaken suffix (fun _ h => h.2)⟩,
            (marked_forward_of_tail edge).2⟩

/-- Rebuilding an attachment from the ancestral boundary. If adding a
parent at the front causes a repeated vertex, simplify the marked collider
walk. A resulting one-edge forward arrow to a root is impossible for a
vertex outside P0. -/
theorem collider_or_parent_has_attachment {roots allowedAnc globalC : V → Prop}
    {o : V} (notRoot : ¬ roots o) (notRootParent : ∀ w, roots w → ¬ g.directed o w)
    (allIncluded : ∀ v, AncestralCollider g roots allowedAnc v → globalC v)
    (inBoundary : CollidersAndParents g roots allowedAnc o) :
    Attached g roots (fun v => globalC v ∧ allowedAnc v) o := by
  rcases inBoundary with ⟨_, w, root, inside, path⟩ | ⟨first, included, edge⟩
  · obtain ⟨i, t, inner, simple, keptFirst, keptLast⟩ :=
      simplify_collider_walk (collider_walk_with_global_interiors allIncluded path root rfl)
        (different_of_collider path)
    have allHeads : i = true := keptFirst rfl
    exact ⟨w, root, i, inner, (keptLast rfl) ▸ simple, fun _ => allHeads⟩
  · have globallyIncluded := allIncluded first included
    obtain ⟨allowed, w, root, _, path⟩ := included
    have different : o ≠ w := fun eq => notRoot (eq.symm ▸ root)
    have suffix := collider_walk_with_global_interiors allIncluded path root rfl
    have pinned := ColliderWalk.prepend (.inl ⟨rfl, rfl, edge⟩)
      ⟨globallyIncluded, allowed⟩ suffix
    obtain ⟨i, t, inner, simple, _, keepsHead⟩ := simplify_collider_walk pinned different
    have headAtRoot := keepsHead rfl
    have finalPath : ColliderPath g (fun v => globalC v ∧ allowedAnc v)
        o i w true inner := headAtRoot ▸ simple
    refine ⟨w, root, i, inner, finalPath, ?_⟩
    intro nil
    subst inner
    cases i with
    | true => rfl
    | false =>
        cases finalPath with
        | single _ arrow =>
            exact (notRootParent w root (marked_forward_of_tail arrow).2).elim

#print axioms ancestral_attachment_is_collider_or_parent
#print axioms collider_or_parent_has_attachment

end NPAdjustment.ConditionII
