import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.InvariantParentFollowing
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.HeadSaturatedSpouseScan

/-! A reversed discriminating support chain with no invariant heads from
the circle vertex cannot contain a nonneighbor of that circle vertex. -/

namespace CtfLean.P1DiscriminatingNeighborScan

open BowDownward LatentProjection MSeparation
open LEGMarkSelection LEGMarkEquivalence LoyalMAGCompletion InvariantMarkBalance
open LoyalHeadSaturatedPaths HeadSaturatedSpouseScan
open InvariantDiscriminatingPrefix InvariantParentFollowing

variable {V : Type} {base : Diagram V}

private theorem spouse_heads {x y : V} (pair : Spouses (headSaturated base) x y) :
    InvariantHead base x y ∧ InvariantHead base y x :=
  pair.elim And.right (fun p => ⟨p.2.2, p.2.1⟩)

private theorem propagate_parent_till_circle (mag : BaseMAG base) {start first final z : V}
    {before after : List V} (future : InvariantSpouseRoute base first after final)
    (initial : InvariantParentColliderPrefix base z start before first)
    (firstParent : InvariantTail base first z)
    (distinct : (start :: (before ++ first :: (after ++ [z]))).Nodup)
    (separated : ¬ GraphAdj base start z)
    (later : ∀ x ∈ after, GraphAdj base x z ∧ ¬ InvariantHead base z x)
    (circle : CircleAt base final z) : False := by
  induction future generalizing before with
  | here => exact circle.2 firstParent
  | @step first next tail final pair suffix ih =>
    have onSuffix := later next List.mem_cons_self
    have both := spouse_heads pair
    have extended := InvariantParentColliderPrefix.add_final_spouse initial firstParent both.1 both.2
    have simpleShort : (start :: (before ++ [first, next, z])).Nodup := by
      have drops : (before ++ first :: next :: [z]).Sublist (before ++ first :: next :: (tail ++ [z])) :=
        ((List.sublist_append_right tail [z]).cons_cons next |>.cons_cons first).append_left before
      exact (drops.cons_cons start).nodup distinct
    have nextParent := invariant_parent_run_forces_next_parent mag extended simpleShort separated onSuffix.1 onSuffix.2
    have longSimple : (start :: ((before ++ [first]) ++ next :: (tail ++ [z]))).Nodup := by
      simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using distinct
    exact ih extended nextParent longSimple (fun x seen => later x (List.mem_cons_of_mem _ seen)) circle

private theorem nonneighbor_fails_before_circle (mag : BaseMAG base) {start first final z : V}
    {after : List V} (incoming : InvariantHead base start first)
    (future : InvariantSpouseRoute base first after final)
    (distinct : (start :: first :: (after ++ [z])).Nodup) (nonneighbor : ¬ GraphAdj base start z)
    (neighbor : ∀ x ∈ first :: after, GraphAdj base x z ∧ ¬ InvariantHead base z x)
    (circle : CircleAt base final z) : False := by
  have unlike : start ≠ z := by
    intro equal
    subst start
    exact (List.nodup_cons.mp distinct).1 (List.mem_cons_of_mem _
      (List.mem_append_right _ List.mem_cons_self))
  have value := neighbor first List.mem_cons_self
  have initially := unshielded_invariant_arrival_forces_first_parent mag unlike nonneighbor incoming value.1 value.2
  exact propagate_parent_till_circle mag future (.edge incoming) initially distinct nonneighbor
    (fun x seen => neighbor x (List.mem_cons_of_mem _ seen)) circle

theorem invariant_spouse_route_to_circle_has_only_neighbors (mag : BaseMAG base)
    {first final z : V} {after : List V} (route : InvariantSpouseRoute base first after final)
    (distinct : (first :: (after ++ [z])).Nodup) (adjFinal : GraphAdj base final z)
    (noHeads : ∀ x ∈ first :: after, ¬ InvariantHead base z x) (circle : CircleAt base final z) :
    ∀ x ∈ first :: after, GraphAdj base x z := by
  induction route with
  | here =>
    intro x seen
    cases List.mem_singleton.mp seen
    exact adjFinal
  | @step first next tail final pair suffix ih =>
    have noLater : ∀ x ∈ next :: tail, ¬ InvariantHead base z x :=
      fun x seen => noHeads x (List.mem_cons_of_mem _ seen)
    have others := ih (List.nodup_cons.mp distinct).2 adjFinal noLater circle
    intro x seen
    rcases List.mem_cons.mp seen with rfl | onward
    · apply Classical.byContradiction
      intro absent
      exact nonneighbor_fails_before_circle mag (spouse_heads pair).1 suffix distinct absent
        (fun x seen => ⟨others x seen, noLater x seen⟩) circle
    · exact others x onward

/-- The initial edge may have a tail at the source. The rest of the
invariant collider chain consists of spouses. -/
theorem discriminating_support_source_neighbors_circle (mag : BaseMAG base)
    {start first final z : V} {after : List V} (incoming : InvariantHead base start first)
    (route : InvariantSpouseRoute base first after final)
    (distinct : (start :: first :: (after ++ [z])).Nodup)
    (adjFinal : GraphAdj base final z) (noHeads : ∀ x ∈ first :: after, ¬ InvariantHead base z x)
    (circle : CircleAt base final z) : GraphAdj base start z := by
  have later := invariant_spouse_route_to_circle_has_only_neighbors mag route (List.nodup_cons.mp distinct).2
    adjFinal noHeads circle
  apply Classical.byContradiction
  intro impossible
  exact nonneighbor_fails_before_circle mag incoming route distinct impossible
    (fun x seen => ⟨later x seen, noHeads x seen⟩) circle

#print axioms discriminating_support_source_neighbors_circle

end CtfLean.P1DiscriminatingNeighborScan
