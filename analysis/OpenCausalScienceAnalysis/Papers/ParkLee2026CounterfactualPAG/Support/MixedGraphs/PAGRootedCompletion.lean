import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGRootedBucketOrientation
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.LoyalMAGCompletion

/-! Connect the rooted standard DAG construction to the project's
semantic circle-completion class and its invariant PAG marks. -/

namespace CtfLean.PAGRootedCompletion

open BowDownward LatentProjection MSeparation LEGMarkEquivalence MaximalProjectionCompletion
open LoyalMAGCompletion CircleComponentOrientation PAGRootedBucketOrientation

variable {V Bucket : Type} {base : Diagram V} {bucket : V → Bucket} {selected : V → Prop}

def possibleParent (base : Diagram V) (p x : V) : Prop :=
  GraphAdj base p x ∧ ¬ InvariantHead base x p

private theorem reverse_adjacency {p x : V} (adjacent : GraphAdj base p x) : GraphAdj base x p := by
  rcases adjacent with forward | back | pair
  · exact .inr (.inl forward)
  · exact .inl back
  · exact .inr (.inr (pair.elim Or.inr Or.inl))

private theorem circle_skeleton (p x : V) :
    GraphAdj (circleSubdiagram base) p x ↔ GraphAdj base p x ∧ CirclePair base p x := by
  constructor
  · rintro (⟨arrow, circle⟩ | ⟨arrow, circle⟩ | (⟨spouse, circle⟩ | ⟨spouse, circle⟩))
    · exact ⟨.inl arrow, circle⟩
    · exact ⟨.inr (.inl arrow), circle.symm⟩
    · exact ⟨.inr (.inr (.inl spouse)), circle⟩
    · exact ⟨.inr (.inr (.inr spouse)), circle.symm⟩
  · rintro ⟨(arrow | arrow | (spouse | spouse)), circle⟩
    · exact .inl ⟨arrow, circle⟩
    · exact .inr (.inl ⟨arrow, circle.symm⟩)
    · exact .inr (.inr (.inl ⟨spouse, circle⟩))
    · exact .inr (.inr (.inr ⟨spouse, circle.symm⟩))

def orientedCircles (order : RootedElimination bucket (possibleParent base) selected) : Diagram V :=
  ⟨fun p x => possibleParent base p x ∧ bucket p = bucket x ∧ order.position x < order.position p,
    fun _ _ => False⟩

private theorem oriented_circles_are_DAG (order : RootedElimination bucket (possibleParent base) selected) :
    BaseMAG (orientedCircles order) := by
  apply pure_acyclic_is_MAG (fun _ _ => id)
  have decreases {x y : V} (path : Ancestor (orientedCircles order).directed x y) :
      order.position y ≤ order.position x := by
    induction path with
    | refl => exact Nat.le_refl _
    | tail _ edge ih => exact Nat.le_trans (Nat.le_of_lt edge.2.2) ih
  exact fun _ _ arrow returns => (Nat.not_le_of_lt arrow.2.2) (decreases returns)

private theorem oriented_circles_preserve_skeleton
    (order : RootedElimination bucket (possibleParent base) selected)
    (membership : ∀ p x, GraphAdj base p x → (bucket p = bucket x ↔ CirclePair base p x))
    (mag : BaseMAG base) (p x : V) :
    GraphAdj (circleSubdiagram base) p x ↔ GraphAdj (orientedCircles order) p x := by
  rw [circle_skeleton]
  constructor
  · rintro ⟨adjacent, circle⟩
    have same := (membership p x adjacent).mpr circle
    have distinct : p ≠ x := by
      intro equal
      subst x
      rcases adjacent with arrow | arrow | spouse
      · exact mag.acyclic p p arrow (.refl p)
      · exact mag.acyclic p p arrow (.refl p)
      · exact (mag.ancestral p p spouse).1 (.refl p)
    rcases Nat.lt_or_gt_of_ne (fun equal => distinct (order.strictWithin p x same equal)) with first | last
    · exact .inr (.inl ⟨⟨reverse_adjacency adjacent, circle.1⟩, same.symm, first⟩)
    · exact .inl ⟨⟨adjacent, circle.2⟩, same, last⟩
  · rintro (⟨⟨adjacent, _⟩, same, _⟩ | ⟨⟨adjacent, _⟩, same, _⟩ | (notThere | notThere))
    · exact ⟨adjacent, (membership p x adjacent).mp same⟩
    · exact ⟨reverse_adjacency adjacent, (membership p x (reverse_adjacency adjacent)).mp same.symm⟩
    · exact notThere.elim
    · exact notThere.elim

private theorem oriented_circles_no_unshielded
    (order : RootedElimination bucket (possibleParent base) selected)
    (membership : ∀ p x, GraphAdj base p x → (bucket p = bucket x ↔ CirclePair base p x))
    (mag : BaseMAG base) (x y z : V) : ¬ UnshieldedCollider (orientedCircles order) x y z := by
  rintro ⟨different, nonadjacent, first | (notThere | notThere), last | (notHere | notHere)⟩
  · have possible := order.laterNeighborsAdjacent x z y first.2.1 last.2.1 first.1 last.1 first.2.2 last.2.2 different
    have circle := (membership x z possible.1).mp (first.2.1.trans last.2.1.symm)
    exact nonadjacent ((oriented_circles_preserve_skeleton order membership mag x z).mp
      ((circle_skeleton x z).mpr ⟨possible.1, circle⟩))
  all_goals first | exact notThere | exact notHere

theorem rooted_circles_complete_to_MAG
    (order : RootedElimination bucket (possibleParent base) selected)
    (membership : ∀ p x, GraphAdj base p x → (bucket p = bucket x ↔ CirclePair base p x))
    (mag : BaseMAG base) (valid : ValidCircleCompletion base) :
    BaseMAG (completeWith base (orientedCircles order)) ∧
      MarkovEquivalent base (completeWith base (orientedCircles order)) :=
  valid (orientedCircles order) (oriented_circles_are_DAG order) (fun _ _ => id)
    (oriented_circles_preserve_skeleton order membership mag) (oriented_circles_no_unshielded order membership mag)

theorem standard_parents_match_completed_MAG
    (order : RootedElimination bucket (possibleParent base) selected)
    (membership : ∀ p x, GraphAdj base p x → (bucket p = bucket x ↔ CirclePair base p x))
    (p x : V) : parentFromElimination order p x ↔ (completeWith base (orientedCircles order)).directed p x := by
  classical
  constructor
  · rintro ⟨⟨adjacent, noHead⟩, outside | earlier⟩
    · exact ⟨adjacent, .inl ⟨Classical.byContradiction (fun noArrives =>
        outside ((membership p x adjacent).mpr ⟨noArrives, noHead⟩)), noHead⟩⟩
    · by_cases same : bucket p = bucket x
      · exact ⟨adjacent, .inr ⟨(membership p x adjacent).mp same, ⟨⟨adjacent, noHead⟩, same, earlier⟩⟩⟩
      · exact ⟨adjacent, .inl ⟨Classical.byContradiction (fun noArrives =>
          same ((membership p x adjacent).mpr ⟨noArrives, noHead⟩)), noHead⟩⟩
  · rintro ⟨adjacent, ⟨head, noHead⟩ | ⟨circles, oriented⟩⟩
    · exact ⟨⟨adjacent, noHead⟩, .inl (fun same => ((membership p x adjacent).mp same).1 head)⟩
    · exact ⟨⟨adjacent, circles.2⟩, .inr oriented.2.2⟩

#print axioms rooted_circles_complete_to_MAG
#print axioms standard_parents_match_completed_MAG

end CtfLean.PAGRootedCompletion
