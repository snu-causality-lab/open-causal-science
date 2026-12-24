import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.InvisibleMAGBow
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGBucketReachability

/-! An arrow out of a selected vertex within its own original circle
bucket is invisible. Any single-edge witness enters the entire bucket.
A longer collider witness would have a spouse of the source as an
internal parent of the arrow's target, which the MAG cannot allow. -/

namespace CtfLean.SelectedBucketInvisibleArrow

open BowDownward LatentProjection InvisibleMAGBow PAGBucketReachability

variable {V Bucket : Type} {base : Diagram V} {bucket : V → Bucket}

def NoInternalSpouses (bucket : V → Bucket) (base : Diagram V) : Prop :=
  ∀ p q, bucket p = bucket q → ¬ Spouses base p q

def UniformOutsideSpouses (bucket : V → Bucket) (base : Diagram V) : Prop :=
  ∀ p q r, bucket p ≠ bucket q → bucket q = bucket r → Spouses base p q → Spouses base p r

private theorem final_spouse {ready : V → Prop} {s a : V} {first last : Bool} {inside : List V}
    (path : ColliderPath base ready s first a last inside) :
    first = true → last = true → ready s → ∃ p, ready p ∧ Spouses base p a := by
  induction path with
  | single _ edge =>
    intro head tail admitted
    subst head tail
    rcases edge with ⟨impossible, _, _⟩ | ⟨_, impossible, _⟩ | ⟨_, _, pair⟩
    · cases impossible
    · cases impossible
    · exact ⟨_, admitted, pair⟩
  | prepend _ _ _ _ admissible _ ih =>
    exact fun _ head _ => ih rfl head admissible

/-- The circle-edge branch of invisibility preservation for the
manuscript's selected standard orientation. -/
theorem selected_internal_arrow_is_invisible (mag : BaseMAG base)
    {possible : V → V → Prop} {selected : V → Prop}
    (orientation : BucketOrientation bucket possible base.directed selected)
    (respects : ∀ p q, base.directed p q → possible p q)
    (noInside : NoInternalSpouses bucket base) (uniform : UniformOutsideSpouses bucket base)
    {a b : V} (chosen : selected a) (same : bucket a = bucket b) (arrow : base.directed a b) :
    InvisibleDirectedEdge base a b := by
  refine ⟨arrow, ?_⟩
  intro s _ mark inside witness
  cases witness with
  | single _ incoming =>
    rcases incoming with ⟨_, _, parent⟩ | ⟨_, impossible, _⟩ | ⟨_, _, pair⟩
    · have outside : bucket s ≠ bucket a := fun h => orientation.chosenSource s a chosen h parent
      exact .inl (orientation.outside s a b outside same (respects s a parent))
    · cases impossible
    · have outside : bucket s ≠ bucket a := fun h => noInside s a h pair
      exact .inr (.inr (uniform s a b outside same pair))
  | prepend _ _ _ _ admitted rest =>
    obtain ⟨p, parent, pair⟩ := final_spouse rest rfl rfl admitted
    have outside : bucket p ≠ bucket a := fun h => noInside p a h pair
    have spouseToTarget := uniform p a b outside same pair
    exact ((mag.ancestral p b spouseToTarget).1 (.tail (.refl p) parent)).elim

#print axioms selected_internal_arrow_is_invisible

end CtfLean.SelectedBucketInvisibleArrow
