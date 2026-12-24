import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGVisibleColliderTransfer
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.SelectedBucketInvisibleArrow

/-! Preserve an invisible edge under the selected-source standard
orientation, in the class-invariant interpretation of PAG marks. -/

namespace CtfLean.SelectedPAGInvisibleArrow

open BowDownward LatentProjection LEGMarkEquivalence LoyalMAGCompletion
open PAGVisibleColliderTransfer InvisibleMAGBow PAGBucketReachability SelectedBucketInvisibleArrow

variable {V Bucket : Type} {base : Diagram V} {bucket : V → Bucket}
variable {possible : V → V → Prop} {selected : V → Prop}

private theorem replace_spouse_in_bucket (noInside : NoInternalSpouses bucket base)
    (uniform : UniformOutsideSpouses bucket base) {d p q : V} (same : bucket d = bucket p)
    (linked : Spouses base p q) : Spouses base d q := by
  have outside : bucket q ≠ bucket p := fun eq => noInside p q eq.symm linked
  have goes := uniform q p d outside same.symm (linked.elim Or.inr Or.inl)
  exact goes.elim Or.inr Or.inl

private theorem selected_head_is_invariant
    (orientation : BucketOrientation bucket possible base.directed selected)
    (noInside : NoInternalSpouses bucket base)
    (outsideInv : ∀ p q, bucket p ≠ bucket q → HeadInto base p q → InvariantHead base p q)
    {p q : V} (choice : selected q) (head : HeadInto base p q) : InvariantHead base p q := by
  have outside : bucket p ≠ bucket q := by
    intro same
    rcases head with parent | pair
    · exact orientation.chosenSource p q choice same parent
    · exact noInside p q same pair
  exact outsideInv p q outside head

/-- If the first arrowhead was created by the orientation of a circle
edge, jump over its target along the following invariant spouse edge. -/
theorem visibility_path_can_start_with_invariant_head
    (orientation : BucketOrientation bucket possible base.directed selected)
    (noInside : NoInternalSpouses bucket base) (uniform : UniformOutsideSpouses bucket base)
    (outsideInv : ∀ p q, bucket p ≠ bucket q → HeadInto base p q → InvariantHead base p q)
    (invariantSpouses : ∀ p q, Spouses base p q → InvariantHead base p q ∧ InvariantHead base q p)
    {ok : V → Prop} {d x : V} {first : Bool} {inside : List V}
    (chosen : selected x) (path : ColliderPath base ok d first x true inside) :
    ∃ mark interior, ColliderPath base ok d mark x true interior ∧
      InvariantHead base d (interior.headD x) := by
  classical
  cases path with
  | single different incoming =>
    exact ⟨_, [], .single different incoming,
      selected_head_is_invariant orientation noInside outsideInv chosen (marked_into incoming)⟩
  | @prepend d p x rest mark _ unequal distinct fresh first admitted suffix =>
    by_cases previous : InvariantHead base d p
    · exact ⟨_, p :: rest, .prepend unequal distinct fresh first admitted suffix, previous⟩
    have inSame : bucket d = bucket p := Classical.byContradiction
      (fun outside => previous (outsideInv d p outside (marked_into first)))
    cases suffix with
    | single _ next =>
      have replace := replace_spouse_in_bucket noInside uniform inSame (marked_spouses next)
      exact ⟨true, [], .single distinct (.inr (.inr ⟨rfl, rfl, replace⟩)), (invariantSpouses d x replace).1⟩
    | @prepend p q x later _ _ _ _ _ next pending remainder =>
      have replace := replace_spouse_in_bucket noInside uniform inSame (marked_spouses next)
      have noQ : d ≠ q := fun equal => fresh (List.mem_cons.mpr (.inl equal))
      have noLater : d ∉ later := fun belongs => fresh (List.mem_cons.mpr (.inr belongs))
      exact ⟨true, q :: later, .prepend noQ distinct noLater (.inr (.inr ⟨rfl, rfl, replace⟩)) pending remainder,
        (invariantSpouses d q replace).1⟩

/-- An original class-invisible possible-parent arrow remains invisible
in the selected standard MAG. The first head and all parent constraints
of any proposed visibility witness would already be class invariant. -/
theorem invisibility_persists_in_selected_orientation (mag : BaseMAG base)
    (orientation : BucketOrientation bucket possible base.directed selected)
    (noInside : NoInternalSpouses bucket base) (uniform : UniformOutsideSpouses bucket base)
    (outsideInv : ∀ p q, bucket p ≠ bucket q → HeadInto base p q → InvariantHead base p q)
    (invariantSpouses : ∀ p q, Spouses base p q → InvariantHead base p q ∧ InvariantHead base q p)
    {source target : V} (chosen : selected source) (arrow : base.directed source target)
    (noVisibility : ¬ InvariantVisibility base source target) :
    InvisibleDirectedEdge base source target := by
  refine ⟨arrow, ?_⟩
  intro d different _ _ witness
  apply Classical.byContradiction
  intro nonadjacent
  obtain ⟨_, _, fixedHead, invariant⟩ := visibility_path_can_start_with_invariant_head orientation
    noInside uniform outsideInv invariantSpouses chosen witness
  exact noVisibility (invariant_visibility_of_first_invariant_head mag invariantSpouses arrow
    different nonadjacent fixedHead invariant)

#print axioms visibility_path_can_start_with_invariant_head
#print axioms invisibility_persists_in_selected_orientation

end CtfLean.SelectedPAGInvisibleArrow
