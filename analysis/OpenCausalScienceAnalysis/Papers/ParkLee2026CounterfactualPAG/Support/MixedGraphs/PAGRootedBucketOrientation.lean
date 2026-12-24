import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelOrientedRows

/-! Turn the rooted perfect-elimination orders of the original circle
buckets into one acyclic standard orientation. Later vertices in an
elimination order point toward earlier ones. -/

namespace CtfLean.PAGRootedBucketOrientation

open PAGBucketReachability PAGParallelOrientedRows

variable {V Bucket : Type}

structure RootedElimination (bucket : V → Bucket) (possible : V → V → Prop)
    (selected : V → Prop) where
  position : V → Nat
  width : Nat
  bounded : ∀ x, position x < width
  strictWithin : ∀ x y, bucket x = bucket y → position x = position y → x = y
  rootLast : ∀ x y, selected y → bucket x = bucket y → x ≠ y → position x < position y
  laterNeighborsAdjacent : ∀ x y z, bucket x = bucket z → bucket y = bucket z →
    possible x z → possible y z → position z < position x → position z < position y →
    x ≠ y → possible x y

variable {bucket : V → Bucket} {possible : V → V → Prop} {selected : V → Prop}

def parentFromElimination (order : RootedElimination bucket possible selected) (p x : V) : Prop :=
  possible p x ∧ (bucket p ≠ bucket x ∨ order.position x < order.position p)

def standardGraph (order : RootedElimination bucket possible selected) (bucketRank : Bucket → Nat)
    (forward : ∀ p x, possible p x → bucket p ≠ bucket x → bucketRank (bucket p) < bucketRank (bucket x)) :
    WorldTerms.Graph V where
  parent := parentFromElimination order
  rank x := bucketRank (bucket x) * order.width + (order.width - order.position x)
  parentBefore := by
    intro p x edge
    have positionP := order.bounded p
    have positionX := order.bounded x
    by_cases same : bucket p = bucket x
    · have towardEarlier := edge.2.resolve_left (fun apart => apart same)
      rw [same]
      omega
    · have across := Nat.mul_le_mul_right order.width
        (show bucketRank (bucket p) + 1 ≤ bucketRank (bucket x) from forward p x edge.1 same)
      rw [Nat.add_mul, Nat.one_mul] at across
      omega

theorem standard_orientation_from_rooted_elimination (order : RootedElimination bucket possible selected)
    (insideSymmetric : ∀ p x, bucket p = bucket x → possible p x → possible x p)
    (loopless : ∀ x, ¬ possible x x)
    (uniform : ∀ p x y, bucket p ≠ bucket x → bucket x = bucket y → possible p x → possible p y) :
    BucketOrientation bucket possible (parentFromElimination order) selected := by
  classical
  have oppositeRanks (p x : V) (same : bucket p = bucket x) (unequal : p ≠ x) :
      order.position p < order.position x ∨ order.position x < order.position p :=
    Nat.lt_or_gt_of_ne (fun equal => unequal (order.strictWithin p x same equal))
  have inside (p x : V) (same : bucket p = bucket x) (edge : possible p x) :
      parentFromElimination order p x ∨ parentFromElimination order x p := by
    have unequal : p ≠ x := fun equal => loopless x (equal ▸ edge)
    rcases oppositeRanks p x same unequal with left | right
    · exact .inr ⟨insideSymmetric p x same edge, .inr left⟩
    · exact .inl ⟨edge, .inr right⟩
  refine ⟨inside, ?_, ?_, ?_⟩
  · intro p q x first same left right
    by_cases equal : p = q
    · exact .inl equal
    · exact .inr (inside p q (first.trans same.symm)
        (order.laterNeighborsAdjacent p q x first same left.1 right.1
          (left.2.resolve_left (fun apart => apart first))
          (right.2.resolve_left (fun apart => apart same)) equal))
  · intro p x chosen same edge
    have unequal : p ≠ x := fun equal => loopless x (equal ▸ edge.1)
    have before := order.rootLast p x chosen same unequal
    have backwards := edge.2.resolve_left (fun apart => apart same)
    exact Nat.lt_irrefl _ (Nat.lt_trans before backwards)
  · intro p x y outside same edge
    exact ⟨uniform p x y outside same edge, .inl (fun slip => outside (slip.trans same.symm))⟩

/-- Choosing a source at the end of each elimination order introduces no
arrowhead there. Cross-bucket incoming edges and all spouses retain their
original arrowheads. -/
theorem selected_has_no_new_arrowhead
    (order : RootedElimination bucket possible selected)
    {originalHead spouses : V → V → Prop}
    (acrossHead : ∀ p x, bucket p ≠ bucket x → possible p x → originalHead p x)
    (spouseHead : ∀ p x, spouses p x → originalHead p x)
    (insideSymmetric : ∀ p x, bucket p = bucket x → possible p x → possible x p)
    (loopless : ∀ x, ¬ possible x x)
    (uniform : ∀ p x y, bucket p ≠ bucket x → bucket x = bucket y → possible p x → possible p y)
    {p x : V} (chosen : selected x) (head : parentFromElimination order p x ∨ spouses p x) :
    originalHead p x := by
  rcases head with incoming | pair
  · have orientation := standard_orientation_from_rooted_elimination order insideSymmetric loopless uniform
    exact acrossHead p x (fun same => orientation.chosenSource p x chosen same incoming) incoming.1
  · exact spouseHead p x pair

/-- Assemble the selected standard MAG interface from rooted circle-bucket
orders and the standard completion theorem for the original PAG. -/
theorem selected_orientations_of_rooted_elimination
    (bucketRank : Bucket → Nat)
    (forward : ∀ p x, possible p x → bucket p ≠ bucket x → bucketRank (bucket p) < bucketRank (bucket x))
    (insideSymmetric : ∀ p x, bucket p = bucket x → possible p x → possible x p)
    (loopless : ∀ x, ¬ possible x x)
    (uniform : ∀ p x y, bucket p ≠ bucket x → bucket x = bucket y → possible p x → possible p y)
    (orders : ∀ picks, OneSourcePerBucket bucket picks → Nonempty (RootedElimination bucket possible picks))
    (compatible : WorldTerms.Graph V → Prop)
    (standardCompletion : ∀ picks (order : RootedElimination bucket possible picks),
      compatible (standardGraph order bucketRank forward)) :
    SelectedOrientations bucket possible compatible := by
  intro picks admissible
  obtain ⟨order⟩ := orders picks admissible
  exact ⟨standardGraph order bucketRank forward, standardCompletion picks order,
    standard_orientation_from_rooted_elimination order insideSymmetric loopless uniform⟩

#print axioms standard_orientation_from_rooted_elimination
#print axioms selected_has_no_new_arrowhead
#print axioms selected_orientations_of_rooted_elimination

end CtfLean.PAGRootedBucketOrientation
