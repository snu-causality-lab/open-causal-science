import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.JointOutcomeBoundary
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.OrdinaryProjectionAdapter

namespace NPAdjustment.JointProjectionObservedSupport

open CtfLean.BowDownward CtfLean.MSeparation
open NPAdjustment.ConditionII (augment)
open NPAdjustment.SetEndpointAugmentation NPAdjustment.JointOutcomeBoundary
open NPAdjustment.OrdinaryProjectionAdapter (projection)

variable {V : Type}

def supported (g : Diagram V) (observed : V → Prop) : Prop :=
  (∀ {x y}, g.directed x y → observed x ∧ observed y) ∧
  (∀ {x y}, g.bidirected x y → observed x ∧ observed y)

theorem projection_supported (edge : Rel V) (observed : V → Prop) :
    supported (projection edge observed) observed :=
  ⟨fun {_ _} arrow => ⟨arrow.1, arrow.2.1⟩, fun {_ _} spouse => ⟨spouse.1, spouse.2.1⟩⟩

theorem backdoor_supported {g : Diagram V} {observed sources : V → Prop} {target : V}
    (support : supported g observed) : supported (properBackdoor g sources target) observed :=
  ⟨fun {_ _} arrow => support.1 arrow.1, support.2⟩

private theorem marked_endpoints {g : Diagram V} {observed : V → Prop} {x y : V} {i o : Bool}
    (support : supported g observed) (mark : markedEdge g x i y o) : observed x ∧ observed y := by
  rcases mark with ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e | e⟩
  · exact support.1 e
  · exact (support.1 e).symm
  · exact support.2 e
  · exact (support.2 e).symm

private theorem collider_path_endpoints {g : Diagram V} {observed within : V → Prop} {x y : V}
    {i o : Bool} {inside : List V} (support : supported g observed)
    (path : ColliderPath g within x i y o inside) : observed x ∧ observed y := by
  induction path with
  | single _ edge => exact marked_endpoints support edge
  | prepend _ _ _ edge _ _ ih => exact ⟨(marked_endpoints support edge).1, ih.2⟩


/-- Every vertex of a nonempty collider path is in the graph's observed support. -/
theorem collider_path_observed {g : Diagram V} {observed within : V → Prop} {x y : V}
    {i o : Bool} {inside : List V} (support : supported g observed)
    (path : ColliderPath g within x i y o inside) :
    observed x ∧ observed y ∧ ∀ v ∈ inside, observed v := by
  induction path with
  | single _ edge => exact ⟨(marked_endpoints support edge).1, (marked_endpoints support edge).2,
      fun _ member => (List.not_mem_nil member).elim⟩
  | prepend _ _ _ edge _ _ ih =>
    refine ⟨(marked_endpoints support edge).1, ih.2.1, ?_⟩
    intro v member
    rcases List.mem_cons.mp member with rfl | later
    · exact (marked_endpoints support edge).2
    · exact ih.2.2 v later

theorem boundary_observed {g : Diagram V} {observed within causal : V → Prop} {v : V}
    (support : supported g observed) (inBoundary : boundary g within causal v) : observed v := by
  obtain ⟨_, _, _, _, _, _, _, _, path⟩ := inBoundary
  exact (collider_path_endpoints support path).2

theorem runge_observed {edge : Rel V} {observed sources : V → Prop} {target v : V}
    (inRunge : runge (projection edge observed) sources target v) : observed v :=
  boundary_observed (backdoor_supported (projection_supported edge observed)) inRunge

theorem ssr_observed {edge : Rel V} {observed sources : V → Prop} {target v : V}
    (inSSR : ssr (projection edge observed) sources target v) : observed v :=
  boundary_observed (backdoor_supported (projection_supported edge observed)) inSSR

private theorem internal_observed {g : Diagram V} {observed : V → Prop} {ok : V → Bool → Bool → Prop}
    {x y : V} {i o : Bool} {inside : List V} (support : supported g observed)
    (walk : MixedWalk g ok x i y o inside) : ∀ v ∈ inside, observed v := by
  induction walk with
  | edge _ => intro v member; exact (List.not_mem_nil member).elim
  | prepend e _ _ ih =>
    intro v member
    rcases List.mem_cons.mp member with rfl | later
    · exact (marked_endpoints support e).2
    · exact ih v later

private theorem reachable_observed {g : Diagram V} {observed : V → Prop} {x y : V}
    (support : supported g observed) (seenX : observed x) (route : Ancestor g.directed x y) : observed y := by
  cases route with
  | refl => exact seenX
  | tail _ e => exact (support.1 e).2

private theorem trim_active_at {g : Diagram V} {observed selected : V → Prop} {v : V} {i o : Bool}
    (support : supported g observed) (seenV : observed v) :
    ActiveAt g selected v i o ↔ ActiveAt g (fun x => selected x ∧ observed x) v i o := by
  constructor
  · intro turn
    refine ⟨?_, fun notHead hv => turn.2 notHead hv.1⟩
    intro heads
    obtain ⟨u, inSelected, route⟩ := turn.1 heads
    exact ⟨u, ⟨inSelected, reachable_observed support seenV route⟩, route⟩
  · intro turn
    refine ⟨?_, fun notHead hv => turn.2 notHead ⟨hv, seenV⟩⟩
    intro heads
    obtain ⟨u, inSelected, route⟩ := turn.1 heads
    exact ⟨u, inSelected.1, route⟩

/-- Removing all vertices outside the graph's edge support from a
conditioning set leaves every m-separation unchanged. -/
theorem separated_trim_iff {g : Diagram V} {observed selected : V → Prop} {x y : V}
    (support : supported g observed) :
    MSeparated g selected x y ↔ MSeparated g (fun v => selected v ∧ observed v) x y := by
  apply not_congr
  constructor
  · rintro ⟨i, o, inside, active, distinct⟩
    exact ⟨i, o, inside, active.mapInterior (fun v member _ _ turn =>
      (trim_active_at support (internal_observed support active v member)).mp turn), distinct⟩
  · rintro ⟨i, o, inside, active, distinct⟩
    exact ⟨i, o, inside, active.mapInterior (fun v member _ _ turn =>
      (trim_active_at support (internal_observed support active v member)).mpr turn), distinct⟩

theorem projected_valid_trim {edge : Rel V} {observed sources selected : V → Prop} {target : V}
    (adjusts : valid (projection edge observed) sources target selected) :
    valid (projection edge observed) sources target (fun v => selected v ∧ observed v) := by
  refine ⟨fun {_} hz => adjusts.1 hz.1, ?_⟩
  intro a ha
  exact (separated_trim_iff (backdoor_supported (projection_supported edge observed))).mp (adjusts.2 a ha)

end NPAdjustment.JointProjectionObservedSupport

#print axioms NPAdjustment.JointProjectionObservedSupport.runge_observed
#print axioms NPAdjustment.JointProjectionObservedSupport.ssr_observed
#print axioms NPAdjustment.JointProjectionObservedSupport.projected_valid_trim

#print axioms NPAdjustment.JointProjectionObservedSupport.collider_path_observed
