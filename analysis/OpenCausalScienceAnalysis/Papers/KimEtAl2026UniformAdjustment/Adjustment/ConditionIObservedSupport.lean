import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.ProjectedConditionICuts

/-! # Restrict conditioning in the projected Condition I to observed vertices -/

namespace NPAdjustment.ProjectedConditionICuts

open CtfLean.BowDownward CtfLean.MSeparation
open NPAdjustment.ConditionII NPAdjustment.OrdinaryProjectionAdapter
open NPAdjustment.ProjectionAdjustmentInterface

variable {V : Type} {e : Rel V} {obs : V → Prop} {a y : V}

private theorem backdoor_walk_for_original_condition {z : V → Prop}
    {s t : V} {i o : Bool} {inside : List V}
    (walk : MixedWalk (backdoor (projection e obs) a (CausalRoot (projection e obs) a y))
      (ActiveAt (backdoor (projection e obs) a (CausalRoot (projection e obs) a y))
        (fun v => obs v ∧ z v)) s i t o inside) :
    MixedWalk (backdoor (projection e obs) a (CausalRoot (projection e obs) a y))
      (ActiveAt (backdoor (projection e obs) a (CausalRoot (projection e obs) a y)) z) s i t o inside := by
  induction walk with
  | edge mark => exact .edge mark
  | prepend mark old _ rest =>
      have insideObserved := (projected_mark_endpoints (marked_from_backdoor mark)).2
      refine .prepend mark ⟨?_, fun notCollider belongs => old.2 notCollider ⟨insideObserved, belongs⟩⟩ rest
      intro heads
      obtain ⟨v, hv, route⟩ := old.1 heads
      exact ⟨v, hv.2, route⟩

/-- The observed restriction does not remove any necessary collider on the
witness path or turn a valid witness set into an invalid one. -/
theorem observed_failure_iff_not_condition_i :
    ObservedFailure e a y obs ↔ ¬ ConditionI (projection e obs) a y := by
  constructor
  · rintro ⟨n, w, inside, z, boundary, root, path, ⟨_, allowed, valid⟩, atN, atInside⟩ holds
    exact holds ⟨n, w, inside, z, boundary, root, path, allowed, valid, atN, atInside⟩
  · intro fails
    obtain ⟨n, w, inside, z, boundary, root, path, allowed, valid, atN, atInside⟩ :=
      Classical.not_not.mp fails
    let observedZ := fun v => obs v ∧ z v
    have nObserved : obs n := by
      obtain ⟨p, _, mark⟩ := boundary.2.2
      exact (projected_mark_endpoints mark).2
    have innerObserved : ∀ v ∈ inside, obs v := by
      intro v hv
      obtain ⟨_, _, _, _, innerPath⟩ := collider_internal_membership path hv
      cases innerPath with
      | single _ mark => exact (projected_mark_endpoints mark).1
      | prepend _ _ _ mark _ _ => exact (projected_mark_endpoints mark).1
    refine ⟨n, w, inside, observedZ, boundary, root, path,
      ⟨fun _ h => h.1, fun v h => allowed v h.2, ?_⟩,
      ⟨nObserved, atN⟩, fun v hv => ⟨innerObserved v hv, atInside v hv⟩⟩
    rintro ⟨i, o, nodes, walk, simple⟩
    exact valid ⟨i, o, nodes, backdoor_walk_for_original_condition walk, simple⟩

#print axioms observed_failure_iff_not_condition_i

end NPAdjustment.ProjectedConditionICuts
