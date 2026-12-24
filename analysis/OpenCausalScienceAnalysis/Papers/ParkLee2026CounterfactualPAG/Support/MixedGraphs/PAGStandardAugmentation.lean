import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGRootedCompletion
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGBucketElimination
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.SelectedPAGInvisibleArrow
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.InvisibleMAGBowCompatibility
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.LoyalHeadSaturatedPaths

/-! The selected standard orientation and its compatible single-bow
augmentation with the original PAG's class-invariant marks. -/

namespace CtfLean.PAGStandardAugmentation

open BowDownward LatentProjection MSeparation LEGMarkSelection LEGMarkEquivalence
open LoyalMAGCompletion LoyalHeadSaturatedPaths InvariantMarkBalance InvariantDiscriminatingPrefix
open PAGBucketReachability PAGParallelOrientedRows PAGParallelInvisibleOrientation
open PAGRootedBucketOrientation PAGBucketElimination PAGRootedCompletion
open SelectedBucketInvisibleArrow SelectedPAGInvisibleArrow PAGVisibleColliderTransfer
open InvisibleMAGBowCompatibility LEGResponseRepresentation PAGCoverMembers

variable {V Bucket : Type} {reference : Diagram V} {bucket : V → Bucket}

def StandardDirectedPart (reference : Diagram V) (graph : WorldTerms.Graph V) : Prop :=
  ∃ circles, let mag := completeWith reference circles
    BaseMAG mag ∧ MarkovEquivalent reference mag ∧ (∀ p x, graph.parent p x ↔ mag.directed p x)

def DiagramInClass (reference : Diagram V) (graph : WorldTerms.Graph V)
    (bidirected : V → V → Prop) : Prop :=
  ∃ mag, BaseMAG mag ∧ MarkovEquivalent mag reference ∧ CompatibleWith mag ⟨graph.parent, bidirected⟩

abbrev BucketMarks (reference : Diagram V) (bucket : V → Bucket) : Prop :=
  ∀ p x, GraphAdj reference p x → (bucket p = bucket x ↔ CirclePair reference p x)

private theorem adj_symm {p x : V} (e : GraphAdj reference p x) : GraphAdj reference x p := by
  rcases e with direct | back | pair
  · exact .inr (.inl direct)
  · exact .inl back
  · exact .inr (.inr (pair.elim Or.inr Or.inl))

theorem standard_orientations_of_bucket_marks [DecidableEq V] [Fintype V]
    (mag : BaseMAG reference) (valid : ValidCircleCompletion reference)
    (membership : BucketMarks reference bucket)
    (existsTwo : TwoSimplicialVertices bucket (possibleParent reference))
    (bucketRank : Bucket → Nat)
    (forward : ∀ p x, possibleParent reference p x → bucket p ≠ bucket x →
      bucketRank (bucket p) < bucketRank (bucket x))
    (incoming : ∀ p x y, bucket p ≠ bucket x → bucket x = bucket y →
      possibleParent reference p x → possibleParent reference p y) :
    SelectedOrientations bucket (possibleParent reference) (StandardDirectedPart reference) := by
  refine selected_orientations_of_rooted_elimination bucketRank forward ?_ ?_ incoming
    (fun _ picks => rooted_elimination_exists_from_simplicial_vertices existsTwo picks)
    (StandardDirectedPart reference) ?_
  · intro p x same edge
    exact ⟨adj_symm edge.1, ((membership p x edge.1).mp same).1⟩
  · intro x edge
    rcases edge.1 with arrow | arrow | pair
    · exact mag.acyclic x x arrow (.refl _)
    · exact mag.acyclic x x arrow (.refl _)
    · exact (mag.ancestral x x pair).1 (.refl _)
  · intro _ order
    have allowed := rooted_circles_complete_to_MAG order membership mag valid
    exact ⟨orientedCircles order, allowed.1, allowed.2, standard_parents_match_completed_MAG order membership⟩

theorem standard_parent_is_possible {graph : WorldTerms.Graph V}
    (standard : StandardDirectedPart reference graph) {p x : V} (arrow : graph.parent p x) :
    possibleParent reference p x := by
  obtain ⟨circles, _, _, agrees⟩ := standard
  obtain ⟨adjacent, ⟨_, noHead⟩ | ⟨pair, _⟩⟩ := (agrees p x).mp arrow
  · exact ⟨adjacent, noHead⟩
  · exact ⟨adjacent, pair.2⟩

theorem internal_possible_parent_is_invisible (membership : BucketMarks reference bucket)
    (p x : V) (same : bucket p = bucket x) (edge : possibleParent reference p x) :
    ¬ InvariantVisibility reference p x := by
  intro visible
  apply ((membership p x edge.1).mp same).1
  intro candidate mag sameClass
  exact .inl (visible.1 candidate mag sameClass)

private theorem parent_prefix_changes_base {other : Diagram V} (equiv : MarkovEquivalent other reference)
    {s x y : V} {internal : List V} (prefixRoute : InvariantParentColliderPrefix other y s internal x) :
    InvariantParentColliderPrefix reference y s internal x := by
  have head {p x : V} (inv : InvariantHead other p x) : InvariantHead reference p x :=
    fun candidate valid sameClass => inv candidate valid (MarkovEquivalent.trans equiv sameClass)
  have arrow {p x : V} (inv : InvariantTail other p x) : InvariantTail reference p x :=
    fun candidate valid sameClass => inv candidate valid (MarkovEquivalent.trans equiv sameClass)
  induction prefixRoute with
  | edge first => exact .edge (head first)
  | prepend first parent backwards _ ih => exact .prepend (head first) (arrow parent) (head backwards) ih

private theorem visibility_changes_base {other : Diagram V} (mag : BaseMAG reference) (otherMAG : BaseMAG other)
    (equiv : MarkovEquivalent reference other) {s t : V} (visible : InvariantVisibility other s t) :
    InvariantVisibility reference s t := by
  obtain ⟨parent, d, internal, simple, nonadjacent, prefixRoute⟩ := visible
  have backwards := MarkovEquivalent.symm equiv
  exact ⟨fun candidate valid sameClass => parent candidate valid (MarkovEquivalent.trans backwards sameClass),
    d, internal, simple, fun adj => nonadjacent ((equivalent_same_skeleton mag otherMAG equiv _ _).mp adj),
    parent_prefix_changes_base backwards prefixRoute⟩

private theorem completed_spouses_iff {circles : Diagram V} {p x : V} :
    Spouses (completeWith reference circles) p x ↔ Spouses (headSaturated reference) p x := by
  rfl

private theorem invariants_of_completed_spouses {circles : Diagram V} {p x : V}
    (paired : Spouses (completeWith reference circles) p x) :
    GraphAdj reference p x ∧ InvariantHead reference p x ∧ InvariantHead reference x p := by
  rcases paired with one | two
  · exact one
  · exact ⟨adj_symm two.1, two.2.2, two.2.1⟩

/-- The exact augmentation interface of the parallel negative procedure,
derived from the selected MAG's class-invariant marks. -/
theorem standard_selected_augmentation
    (mag : BaseMAG reference) (membership : BucketMarks reference bucket)
    (uniform : ∀ p x y, bucket p ≠ bucket x → bucket x = bucket y →
      Spouses (headSaturated reference) p x → Spouses (headSaturated reference) p y) :
    InvisibleEdgeAugmentation bucket (possibleParent reference)
      (fun p x => ¬ InvariantVisibility reference p x) (StandardDirectedPart reference)
      (DiagramInClass reference) := by
  apply parallel_augmentation_of_MAG_invisibility
  intro graph selected standard orientation source child chosen unclear arrow
  obtain ⟨circles, valid, belongs, agrees⟩ := standard
  let complete := completeWith reference circles
  have direction : graph.parent = complete.directed :=
    funext fun p => funext fun x => propext (agrees p x)
  have standardGeometry : BucketOrientation bucket (possibleParent reference) complete.directed selected := by
    rw [← direction]
    exact orientation
  have invariantHere {p x : V} (head : InvariantHead reference p x) : InvariantHead complete p x :=
    fun candidate actual eq => head candidate actual (MarkovEquivalent.trans belongs eq)
  have outsideHead (p x : V) (outside : bucket p ≠ bucket x) (head : HeadInto complete p x) :
      InvariantHead complete p x := by
    apply invariantHere
    rcases head with ⟨adjacent, ⟨fixed, _⟩ | ⟨pair, _⟩⟩ | spouses
    · exact fixed
    · exact (outside ((membership p x adjacent).mpr pair)).elim
    · exact (invariants_of_completed_spouses spouses).2.1
  have invariantSpouses (p x : V) (pair : Spouses complete p x) :
      InvariantHead complete p x ∧ InvariantHead complete x p :=
    let recorded := invariants_of_completed_spouses pair
    ⟨invariantHere recorded.2.1, invariantHere recorded.2.2⟩
  have noInternal (p x : V) (same : bucket p = bucket x) (pair : Spouses complete p x) : False := by
    have recorded := invariants_of_completed_spouses pair
    exact ((membership p x recorded.1).mp same).1 recorded.2.1
  have spouseUniform (p x y : V) (outside : bucket p ≠ bucket x) (same : bucket x = bucket y)
      (pair : Spouses complete p x) : Spouses complete p y :=
    completed_spouses_iff.mpr (uniform p x y outside same (completed_spouses_iff.mp pair))
  have invisible := invisibility_persists_in_selected_orientation valid standardGeometry noInternal spouseUniform
    outsideHead invariantSpouses chosen ((agrees source child).mp arrow)
    (fun apparent => unclear (visibility_changes_base mag valid belongs apparent))
  have asDiagram : (⟨graph.parent, complete.bidirected⟩ : Diagram V) = complete := by
    rw [direction]
  refine ⟨complete.bidirected, ?_⟩
  rw [asDiagram]
  exact ⟨valid, MarkovEquivalent.symm belongs, invisible⟩

#print axioms standard_orientations_of_bucket_marks
#print axioms standard_parent_is_possible
#print axioms standard_selected_augmentation

end CtfLean.PAGStandardAugmentation
