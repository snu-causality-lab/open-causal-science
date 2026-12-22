import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.DagAdjustmentCompletion

/-! Decompose an active DAG walk into directed pairs of arms, separated by
colliders. Each collider has an activation arm that stops at its first
conditioned vertex. No directed arm has a conditioned strict predecessor. -/

namespace NPAdjustment.JointPropensity.Trail

open CtfLean.BowDownward CtfLean.MSeparation CtfLean.MaximalProjectionCompletion
open NPAdjustment.DagAdjustmentCompletion (dagView)

variable {V : Type}

def unconditionedSources (edge : Rel V) (cond : V → Prop) : Rel V :=
  fun u v => edge u v ∧ ¬ cond u

private theorem reaches_first_condition_or_open {edge : Rel V} {cond : V → Prop} {w a : V}
    (path : Ancestor edge w a) :
    (∃ t, cond t ∧ Ancestor (unconditionedSources edge cond) w t) ∨
      (Ancestor (unconditionedSources edge cond) w a ∧ ¬ cond a) := by
  classical
  induction path with
  | refl =>
    by_cases hw : cond w
    · exact .inl ⟨w, hw, .refl _⟩
    · exact .inr ⟨.refl _, hw⟩
  | @tail u v _ link ih =>
    rcases ih with reached | ⟨route, hu⟩
    · exact .inl reached
    · have extended := Ancestor.tail route ⟨link, hu⟩
      by_cases hv : cond v
      · exact .inl ⟨v, hv, extended⟩
      · exact .inr ⟨extended, hv⟩

private theorem first_condition {edge : Rel V} {cond : V → Prop} {w a : V}
    (path : Ancestor edge w a) (ha : cond a) :
    ∃ t, cond t ∧ Ancestor (unconditionedSources edge cond) w t := by
  rcases reaches_first_condition_or_open (cond := cond) path with reached | ⟨_, outside⟩
  · exact reached
  · exact (outside ha).elim

private theorem mark_forward {edge : Rel V} {x y : V} {b : Bool}
    (mark : markedEdge (dagView edge) x false y b) : b = true ∧ edge x y := by
  rcases mark with ⟨_, head, arrow⟩ | ⟨impossible, _⟩ | ⟨impossible, _⟩
  · exact ⟨head, arrow⟩
  · cases impossible
  · cases impossible

private theorem mark_backward {edge : Rel V} {x y : V} {b : Bool}
    (mark : markedEdge (dagView edge) x true y b) : b = false ∧ edge y x := by
  rcases mark with ⟨impossible, _⟩ | ⟨_, tail, arrow⟩ | ⟨_, _, h⟩
  · cases impossible
  · exact ⟨tail, arrow⟩
  · exact (h.elim id id).elim

def NoncolliderAt (cond : V → Prop) (v : V) (a b : Bool) : Prop :=
  ¬ (a = true ∧ b = true) ∧ ¬ cond v

private theorem tail_to_endpoint {edge : Rel V} {cond : V → Prop}
    {x y : V} {a b : Bool} {inside : List V}
    (walk : MixedWalk (dagView edge) (NoncolliderAt cond) x a y b inside)
    (tail : a = false) (outside : ¬ cond x) :
    Ancestor (unconditionedSources edge cond) x y := by
  induction walk with
  | @edge s t i o mark =>
    subst i
    exact .tail (.refl _) ⟨(mark_forward mark).2, outside⟩
  | @prepend s next t i incoming outgoing o rest mark atNext suffix ih =>
    subst i
    obtain ⟨rfl, arrow⟩ := mark_forward mark
    have first : Ancestor (unconditionedSources edge cond) s next :=
      .tail (.refl _) ⟨arrow, outside⟩
    cases outgoing with
    | false => exact ancestor_trans first (ih rfl atNext.2)
    | true => exact (atNext.1 ⟨rfl, rfl⟩).elim

/-- A collider-free DAG walk consists of two directed arms from a single
fork or from one of its endpoints. -/
theorem trek_arms {edge : Rel V} {cond : V → Prop} {x y : V} {a b : Bool}
    {inside : List V} (walk : MixedWalk (dagView edge) (NoncolliderAt cond) x a y b inside)
    (startOutside : a = false → ¬ cond x) (endOutside : b = false → ¬ cond y) :
    ∃ apex, Ancestor (unconditionedSources edge cond) apex x ∧
      Ancestor (unconditionedSources edge cond) apex y := by
  induction walk with
  | @edge s t i o mark =>
    cases i with
    | false =>
      exact ⟨s, .refl _, .tail (.refl _) ⟨(mark_forward mark).2, startOutside rfl⟩⟩
    | true =>
      obtain ⟨rfl, arrow⟩ := mark_backward mark
      exact ⟨t, .tail (.refl _) ⟨arrow, endOutside rfl⟩, .refl _⟩
  | @prepend s next t i incoming outgoing o rest mark atNext suffix ih =>
    cases i with
    | false =>
      exact ⟨s, .refl _, tail_to_endpoint (.prepend mark atNext suffix) rfl (startOutside rfl)⟩
    | true =>
      obtain ⟨rfl, arrow⟩ := mark_backward mark
      obtain ⟨apex, left, right⟩ := ih (fun _ => atNext.2) endOutside
      exact ⟨apex, .tail left ⟨arrow, atNext.2⟩, right⟩

/-- Each collider is the shared endpoint of two collider-free pieces.
The additional directed path supplies its report at the conditioning set. -/
inductive ColliderReportPlan (edge : Rel V) (cond : V → Prop) :
    V → Bool → V → Bool → List V → Prop
  | finish {s t : V} {a b : Bool} {inside : List V} :
      MixedWalk (dagView edge) (NoncolliderAt cond) s a t b inside →
      ColliderReportPlan edge cond s a t b []
  | report {s c t : V} {a b : Bool} {inside reports : List V} :
      MixedWalk (dagView edge) (NoncolliderAt cond) s a c true inside →
      (∃ observed, cond observed ∧ Ancestor (unconditionedSources edge cond) c observed) →
      ColliderReportPlan edge cond c true t b reports →
      ColliderReportPlan edge cond s a t b (c :: reports)

/-- All reports needed by an active walk can be scheduled in order along
that walk. No collider-free piece conditions on an interior carrier. -/
theorem collider_report_plan {edge : Rel V} {cond : V → Prop} {x y : V}
    {a b : Bool} {inside : List V}
    (walk : MixedWalk (dagView edge) (ActiveAt (dagView edge) cond) x a y b inside) :
    ∃ reports, ColliderReportPlan edge cond x a y b reports := by
  classical
  induction walk with
  | edge mark => exact ⟨[], .finish (.edge mark)⟩
  | @prepend s next t i incoming outgoing o rest mark atNext suffix ih =>
    obtain ⟨reports, plan⟩ := ih
    by_cases both : incoming = true ∧ outgoing = true
    · obtain ⟨rfl, rfl⟩ := both
      obtain ⟨observed, isConditioned, path⟩ := atNext.1 ⟨rfl, rfl⟩
      exact ⟨next :: reports, .report (.edge mark) (first_condition path isConditioned) plan⟩
    · have turn : NoncolliderAt cond next incoming outgoing := ⟨both, atNext.2 both⟩
      cases plan with
      | finish free => exact ⟨_, .finish (.prepend mark turn free)⟩
      | report free activated tail => exact ⟨_, .report (.prepend mark turn free) activated tail⟩

/-- The final representation needs only pairs of directed arms and one
activation route per junction. No conditioned vertex can forward a raw
signal on one of these arms. -/
inductive RoutedTrail (edge : Rel V) (cond : V → Prop) : V → V → List V → Prop
  | finish {s t : V} (apex : V) :
      Ancestor (unconditionedSources edge cond) apex s →
      Ancestor (unconditionedSources edge cond) apex t →
      RoutedTrail edge cond s t []
  | report {s c t : V} {reports : List V} (apex observed : V) :
      Ancestor (unconditionedSources edge cond) apex s →
      Ancestor (unconditionedSources edge cond) apex c →
      cond observed → Ancestor (unconditionedSources edge cond) c observed →
      RoutedTrail edge cond c t reports →
      RoutedTrail edge cond s t (c :: reports)

theorem ColliderReportPlan.route {edge : Rel V} {cond : V → Prop} {x y : V}
    {a b : Bool} {reports : List V} (plan : ColliderReportPlan edge cond x a y b reports)
    (xOutside : a = false → ¬ cond x) (yOutside : b = false → ¬ cond y) :
    RoutedTrail edge cond x y reports := by
  induction plan with
  | finish free =>
    obtain ⟨apex, left, right⟩ := trek_arms free xOutside yOutside
    exact .finish apex left right
  | report free activated rest ih =>
    obtain ⟨apex, left, right⟩ := trek_arms free xOutside Bool.noConfusion
    obtain ⟨observed, observedCond, activation⟩ := activated
    exact .report apex observed left right observedCond activation (ih Bool.noConfusion yOutside)

theorem active_walk_routed {edge : Rel V} {cond : V → Prop} {x y : V}
    (walk : ActiveWalk (dagView edge) cond x y) (xOutside : ¬ cond x) (yOutside : ¬ cond y) :
    ∃ reports, RoutedTrail edge cond x y reports := by
  obtain ⟨_, _, _, active⟩ := walk
  obtain ⟨reports, plan⟩ := collider_report_plan active
  exact ⟨reports, plan.route (fun _ => xOutside) (fun _ => yOutside)⟩

end NPAdjustment.JointPropensity.Trail

#print axioms NPAdjustment.JointPropensity.Trail.trek_arms
#print axioms NPAdjustment.JointPropensity.Trail.collider_report_plan
#print axioms NPAdjustment.JointPropensity.Trail.active_walk_routed
