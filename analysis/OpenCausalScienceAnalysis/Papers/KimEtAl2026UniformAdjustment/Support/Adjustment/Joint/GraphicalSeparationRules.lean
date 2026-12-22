import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.MixedGraphs.MActiveWalks
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.ConditionIIRetention

/-!
# Graphical intersection, weak union and contraction from marked walks

A path with an added-conditioning target as an internal noncollider
can stop at the first such target. If an enlarged conditioning set opens
an otherwise closed collider, its directed route to an added target
gives a walk that is active before the enlargement. These two path
operations justify the graph rules used in the Condition II proof.
-/

namespace NPAdjustment.ConditionII

open CtfLean.BowDownward CtfLean.MaximalProjectionCompletion
open CtfLean.MSeparation CtfLean.MActiveWalks

variable {V : Type} {g : Diagram V}

theorem ancestor_condition_mono {left right : V → Prop} {v : V}
    (more : ∀ x, left x → right x)
    (before : AncestorOfCondition g left v) : AncestorOfCondition g right v := by
  obtain ⟨q, hq, anc⟩ := before
  exact ⟨q, more q hq, anc⟩

theorem turn_add_targets {condition target enlarged : V → Prop} {v : V} {i o : Bool}
    (turn : ActiveAt g condition v i o)
    (more : ∀ x, condition x → enlarged x)
    (contained : ∀ x, enlarged x → condition x ∨ target x)
    (harmless : ¬ target v ∨ i = true ∧ o = true) :
    ActiveAt g enlarged v i o := by
  refine ⟨fun collider => ancestor_condition_mono more (turn.1 collider), ?_⟩
  intro noCollider included
  rcases contained v included with old | added
  · exact turn.2 noCollider old
  · exact harmless.elim (fun absent => absent added) noCollider

/-- Truncate at the first added target that would block a noncollider.
If no such point is met, keep the old path to its target. In either case
all other targets can be added to the conditioning set. -/
theorem intersection_walk {condition target : V → Prop}
    (disjoint : ∀ v, target v → ¬ condition v)
    {s t : V} {i o : Bool} {inside : List V}
    (path : MixedWalk g (ActiveAt g condition) s i t o inside)
    (ending : target t) :
    ∃ q, target q ∧ ∃ last inner,
      MixedWalk g (ActiveAt g (CutOne (Union condition target) q)) s i q last inner := by
  classical
  induction path with
  | edge e => exact ⟨_, ending, _, [], .edge e⟩
  | @prepend s v t i incoming outgoing o rest mark turn suffix ih =>
      by_cases choose : target v ∧ ¬ (incoming = true ∧ outgoing = true)
      · exact ⟨v, choose.1, incoming, [], .edge mark⟩
      · obtain ⟨q, hq, last, inner, shorter⟩ := ih ending
        have noBlock : ¬ target v ∨ incoming = true ∧ outgoing = true := by
          by_cases belongs : target v
          · exact .inr (Classical.byContradiction (fun no => choose ⟨belongs, no⟩))
          · exact .inl belongs
        have lift : ∀ x, condition x → CutOne (Union condition target) q x := by
          intro x hx
          exact ⟨.inl hx, fun eq => disjoint q hq (eq ▸ hx)⟩
        exact ⟨q, hq, last, v :: inner, .prepend mark
          (turn_add_targets turn lift (fun _ h => h.1) noBlock) shorter⟩

/-- Repeated graphical intersection derived without needing finite-list
enumeration. The contradiction finds a specific leave-one-out endpoint. -/
theorem graphical_intersection {s : V} {target condition : V → Prop}
    (noSource : ¬ target s) (disjoint : ∀ v, target v → ¬ condition v)
    (singletons : ∀ x, target x → MSeparated g (CutOne (Union condition target) x) s x) :
    SetSeparated g s target condition := by
  intro t ht connected
  obtain ⟨i, o, inside, active, _⟩ := connected
  obtain ⟨q, hq, last, shorter, walk⟩ := intersection_walk disjoint active ht
  have distinct : s ≠ q := fun eq => noSource (eq.symm ▸ hq)
  exact singletons q hq
    ((active_walk_iff_mconnected g _ s q distinct).mp ⟨i, last, shorter, walk⟩)

/-- An outgoing directed route from a vertex with no conditioned
descendant is m-active, except for the degenerate length-zero case. -/
theorem directed_without_condition {condition : V → Prop} {s t : V}
    (route : Ancestor g.directed s t) (noConditionedDesc : ¬ AncestorOfCondition g condition s) :
    s = t ∨ ∃ inner, MixedWalk g (ActiveAt g condition) s false t true inner := by
  induction route with
  | refl => exact .inl rfl
  | @tail m t earlier newEdge ih =>
      have next : MixedWalk g (ActiveAt g condition) m false t true [] :=
        .edge (.inl ⟨rfl, rfl, newEdge⟩)
      rcases ih with eq | ⟨inner, before⟩
      · exact .inr ⟨[], eq.symm ▸ next⟩
      · refine .inr ⟨_, before.join ?_ next⟩
        constructor
        · intro both
          cases both.2
        · intro _ hm
          exact noConditionedDesc ⟨m, hm, earlier⟩

/-- If the extra conditioning opens any new collider on this path, stop
at the first one and follow a directed route to an extra target. If
every old turn remains active, use the original endpoint. -/
theorem weak_union_walk {condition target enlarged : V → Prop}
    (more : ∀ x, condition x → enlarged x)
    (contained : ∀ x, enlarged x → condition x ∨ target x)
    {s t : V} {i o : Bool} {inside : List V}
    (path : MixedWalk g (ActiveAt g enlarged) s i t o inside)
    (ending : target t) :
    ∃ q, target q ∧ ∃ last inner, MixedWalk g (ActiveAt g condition) s i q last inner := by
  classical
  induction path with
  | edge e => exact ⟨_, ending, _, [], .edge e⟩
  | @prepend s v t i incoming outgoing o rest mark turn suffix ih =>
      by_cases already : ActiveAt g condition v incoming outgoing
      · obtain ⟨q, hq, last, inner, old⟩ := ih ending
        exact ⟨q, hq, last, v :: inner, .prepend mark already old⟩
      · have heads : incoming = true ∧ outgoing = true := by
          apply Classical.byContradiction
          intro notCollider
          exact already ⟨fun h => (notCollider h).elim,
            fun _ member => turn.2 notCollider (more v member)⟩
        have noDescendant : ¬ AncestorOfCondition g condition v := by
          intro opened
          exact already ⟨fun _ => opened, fun notCollider => (notCollider heads).elim⟩
        obtain ⟨q, included, toQ⟩ := turn.1 heads
        have inTarget := (contained q included).resolve_left (fun h => noDescendant ⟨q, h, toQ⟩)
        rcases directed_without_condition toQ noDescendant with eq | ⟨inner, inherits⟩
        · exact ⟨q, inTarget, incoming, [], eq ▸ MixedWalk.edge mark⟩
        · have newTurn : ActiveAt g condition v incoming false := by
            constructor
            · intro both
              cases both.2
            · intro _ hv
              exact noDescendant ⟨v, hv, .refl v⟩
          exact ⟨q, inTarget, true, v :: inner, .prepend mark newTurn inherits⟩

theorem graphical_weak_union {s : V} {target condition : V → Prop}
    (noSource : ¬ target s) (disjoint : ∀ v, target v → ¬ condition v)
    (joint : SetSeparated g s target condition) {t : V} (ending : target t) :
    MSeparated g (CutOne (Union condition target) t) s t := by
  intro connected
  obtain ⟨i, o, inside, active, _⟩ := connected
  have more : ∀ v, condition v → CutOne (Union condition target) t v := by
    intro v hv
    exact ⟨.inl hv, fun eq => disjoint t ending (eq ▸ hv)⟩
  obtain ⟨q, hq, last, inner, walk⟩ := weak_union_walk more (fun _ h => h.1) active ending
  have distinct : s ≠ q := fun eq => noSource (eq.symm ▸ hq)
  exact joint q hq ((active_walk_iff_mconnected g _ s q distinct).mp ⟨i, last, inner, walk⟩)

/-- Either a target in the added set is already reachable before the
enlargement, or the input path survives adding the target set. -/
theorem contract_walk {condition added : V → Prop} {s t : V} {i o : Bool}
    {inside : List V} (path : MixedWalk g (ActiveAt g condition) s i t o inside) :
    (∃ q, added q ∧ ∃ last inner, MixedWalk g (ActiveAt g condition) s i q last inner) ∨
      MixedWalk g (ActiveAt g (Union condition added)) s i t o inside := by
  classical
  induction path with
  | edge e => exact .inr (.edge e)
  | @prepend s v t i incoming outgoing o rest mark turn suffix ih =>
      by_cases newBlock : added v ∧ ¬ (incoming = true ∧ outgoing = true)
      · exact .inl ⟨v, newBlock.1, incoming, [], .edge mark⟩
      · rcases ih with ⟨q, hq, last, inner, old⟩ | survives
        · exact .inl ⟨q, hq, last, v :: inner, .prepend mark turn old⟩
        · have noBlock : ¬ added v ∨ incoming = true ∧ outgoing = true := by
            by_cases belongs : added v
            · exact .inr (Classical.byContradiction (fun no => newBlock ⟨belongs, no⟩))
            · exact .inl belongs
          exact .inr (.prepend mark
            (turn_add_targets turn (fun _ h => .inl h) (fun _ h => h) noBlock) survives)

theorem graphical_contraction {s : V} {left right condition : V → Prop}
    (noSource : ¬ left s)
    (before : SetSeparated g s left condition)
    (after : SetSeparated g s right (Union condition left)) :
    SetSeparated g s (Union left right) condition := by
  intro t whereT connected
  rcases whereT with fromLeft | fromRight
  · exact before t fromLeft connected
  · obtain ⟨i, o, inside, path, simple⟩ := connected
    rcases contract_walk (added := left) path with ⟨q, hq, last, inner, earlier⟩ | keeps
    · have distinct : s ≠ q := fun eq => noSource (eq.symm ▸ hq)
      exact before q hq
        ((active_walk_iff_mconnected g _ s q distinct).mp ⟨i, last, inner, earlier⟩)
    · exact after t fromRight ⟨i, o, inside, keeps, simple⟩

theorem verified_graphical_rules (g : Diagram V) : GraphicalRules g :=
  ⟨fun _ _ _ => graphical_intersection,
    fun _ _ _ noSource disjoint joint _ ending =>
      graphical_weak_union noSource disjoint joint ending⟩

theorem verified_graphical_contraction (g : Diagram V) : ContractionRule g :=
  fun _ _ _ _ => graphical_contraction

#print axioms graphical_intersection
#print axioms graphical_weak_union
#print axioms graphical_contraction

end NPAdjustment.ConditionII
